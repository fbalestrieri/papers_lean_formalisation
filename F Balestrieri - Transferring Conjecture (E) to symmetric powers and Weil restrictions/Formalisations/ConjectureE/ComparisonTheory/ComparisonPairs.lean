import ConjectureE.ComparisonTheory.ComparisonStages
import ConjectureE.ComparisonTheory.ComparisonAcyclic

/-! # Geometric points of test schemes and sections of the point products -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace Comparison

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement

variable {K L M : Type} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]

variable (p : X ⟶ Spec CField)

abbrev family := fun x : Pt p => morphism x

abbrev Pair (U : X.Etale) := Σ x, Arrows (family p) U x

def pair (u : Pt (U.hom ≫ p)) : Pair p U :=
  ⟨overMap U.hom rfl u,
    toChanged (U := U) (V := top) (morphism u ≫ U.hom) (morphism u)
      (Category.id_comp _).symm⟩

def recover (x : Pt p) (a : Arrows (family p) U x) : pt ⟶ U.left :=
  a.left ≫ pullback.fst U.hom (morphism x)

theorem recover_base (x : Pt p) (a : Arrows (family p) U x) :
    recover p x a ≫ U.hom = morphism x := by
  rw [recover,Category.assoc,pullback.condition,← Category.assoc,
    show a.left ≫ pullback.snd U.hom (morphism x) = 𝟙 _ from MorphismProperty.Over.w a]
  exact Category.id_comp (morphism x)

theorem recover_pair (u : Pt (U.hom ≫ p)) :
    recover p (pair p u).1 (pair p u).2 = morphism u := pullback.lift_fst ..

def fromPair (z : Pair p U) : Pt (U.hom ≫ p) :=
  ⟨recover p z.1 z.2,by
    change recover p z.1 z.2 ≫ U.hom ≫ p = _
    rw [← Category.assoc,recover_base]
    exact z.1.property⟩

theorem pair_ext {x y : Pt p} {a : Arrows (family p) U x} {b : Arrows (family p) U y}
    (h : recover p x a = recover p y b) :
    (⟨x,a⟩ : Pair p U) = ⟨y,b⟩ := by
  have he : x = y := Subtype.ext (by
    change morphism x = morphism y
    rw [← recover_base p x a,← recover_base p y b,h])
  subst y
  apply congrArg (Sigma.mk x)
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · exact h
  · exact (MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm

def index (U : X.Etale) : Pt (U.hom ≫ p) ≃ Pair p U where
  toFun := pair p
  invFun := fromPair p
  left_inv u := Subtype.ext (recover_pair p u)
  right_inv z := pair_ext p (recover_pair p (fromPair p z))

theorem pair_natural (i : V ⟶ U) (x : Pt (V.hom ≫ p)) :
    pair p (overMap i.left (test_over p i) x) =
      (⟨(pair p x).1,(pair p x).2 ≫ (etaleBaseChange (morphism (pair p x).1)).map i⟩ :
        Pair p U) := by
  apply pair_ext
  refine (recover_pair p (overMap i.left (test_over p i) x)).trans ?_
  change morphism x ≫ i.left = ((pair p x).2.left ≫
    ((etaleBaseChange (morphism (pair p x).1)).map i).left) ≫
      pullback.fst U.hom (morphism (pair p x).1)
  rw [Category.assoc,← (etaleBaseChange_square _ i).w,← Category.assoc]
  exact congrArg (· ≫ i.left) (recover_pair p x).symm

abbrev groups (K : Type) [AddCommGroup K] (k : ℕ) := (layer p K k).G

abbrev discontinuous (K : Type) [AddCommGroup K] (k : ℕ) :=
  all (family p) (groups p K k)

def applyPair (s : Sec (discontinuous p K k) U) (z : Pair p U) :
    (layer p K k).G z.1 := s z.1 z.2

theorem reindex {T I : Type} {F : I → Type} (e : T ≃ Σ i, F i) (A : I → Type) :
    Function.Bijective (fun (s : ∀ i, F i → A i) (t : T) => s (e t).1 (e t).2) := by
  constructor
  · intro s u h
    have hu (z : Σ i, F i) : s z.1 z.2 = u z.1 z.2 := by
      obtain ⟨t,rfl⟩ := e.surjective z
      exact congrFun h t
    exact funext fun i => funext fun a => hu ⟨i,a⟩
  · intro u
    let B := fun z : Σ i, F i => A z.1
    let f := e.piCongrLeft B
    refine ⟨fun i a => f u ⟨i,a⟩,funext fun t => ?_⟩
    exact e.piCongrLeft_apply_apply B u t

theorem apply_bijective (U : X.Etale) (K : Type) [AddCommGroup K] (k : ℕ) :
    Function.Bijective (fun (s : Sec (discontinuous p K k) U) (u : Pt (U.hom ≫ p)) =>
      applyPair p s (pair p u)) :=
  reindex (index p U) (fun x => ↥((layer p K k).G x))

end Comparison

end Jet.Analytification

end
end ConjectureE.GeometricCohomology
