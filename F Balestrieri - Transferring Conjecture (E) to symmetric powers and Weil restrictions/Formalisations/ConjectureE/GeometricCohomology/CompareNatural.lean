import ConjectureE.GeometricCohomology.CompareFundamental
import ConjectureE.EtaleScheme.FundamentalGroupMap

/-! # Naturality of analytic continuation under arbitrary smooth complex base change -/

namespace ConjectureE.GeometricCohomology.Jet.Analytification.Comparison
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open EtaleScheme
open scoped unitInterval

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

variable {U V : Scheme.{0}} {u : U ⟶ Spec CField} {v : V ⟶ Spec CField}
    {x y z : Pt u}

open CategoryTheory.Limits

variable {a b : Pt v} (i : V ⟶ U) (hi : i ≫ u = v)

def change : C(Pt v,Pt u) := ⟨overMap i hi,overMap_continuous i hi⟩

theorem change_eq (a : Pt v) : morphism a ≫ i = morphism (change i hi a) := rfl

variable [Smooth u] [Smooth v]

/-- Pullback of finite étale schemes commutes with path lifting. -/
theorem along_change (γ : Path.Homotopic.Quotient a b) (C : Cover U)
    (w : Points (C.over i) (morphism a)) :
    along (γ.map (change i hi)) C (C.project i (change_eq i hi a) w) =
      C.project i (change_eq i hi b) (along γ (C.over i) w) := by
  obtain ⟨γ⟩ := γ
  obtain ⟨L,hL,hp,h₀,h₁⟩ := (along_iff γ (C.over i) w _).mp rfl
  have he : pullback.fst C.p i ≫ C.p ≫ u = (C.over i).p ≫ v := by
    rw [← Category.assoc,pullback.condition,Category.assoc,hi]
    rfl
  apply (along_iff (γ.map (change i hi).continuous) C _ _).mpr
  refine ⟨overMap (pullback.fst C.p i) he ∘ L,
    (overMap_continuous (pullback.fst C.p i) he).comp hL,?_,?_,?_⟩
  · funext t
    change _ = change i hi (γ t)
    rw [← show projection v (C.over i) (L t) = γ t from congrFun hp t]
    exact Subtype.ext (show (morphism (L t) ≫ pullback.fst C.p i) ≫ C.p =
      (morphism (L t) ≫ pullback.snd C.p i) ≫ i by rw [Category.assoc,pullback.condition,
      Category.assoc])
  · exact congrArg (fun z => z ≫ pullback.fst C.p i) h₀
  exact congrArg (fun z => z ≫ pullback.fst C.p i) h₁

/-- Naturality of the comparison homomorphism in the pointed smooth
complex scheme. -/
theorem natural (a : Pt v) (g : FundamentalGroup (Pt v) a) :
    toEtale (change i hi a) (FundamentalGroup.map (change i hi) a g) =
      pushFundamental i (change_eq i hi a) (toEtale a g) := by
  apply Iso.ext
  apply NatTrans.ext
  funext C
  apply FintypeCat.hom_ext
  intro z
  obtain ⟨w,rfl⟩ := (C.project i (change_eq i hi a)).surjective z
  exact (along_change i hi (FundamentalGroup.toPath g) C w).trans
    (baseAction_project i (change_eq i hi a) (toEtale a g) C w).symm

end
end ConjectureE.GeometricCohomology.Jet.Analytification.Comparison
