import Transfer.WeilExtension

/-!
# Products of proper schemes over a field

The product used for the exterior product is specified by its projections
and their universal property on all test schemes. This lets one work
directly on the scalar extension of the Weil restriction.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ProjectiveWeil
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I k : Type} [Field k] {X : I → Scheme.{0}} {Y : Scheme.{0}}
    (p : ∀ i, X i ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))

/-- The projections exhibit q as the product of the p i in k-schemes. -/
structure SchemeProduct where
  proj : ∀ i, OverHom q (p i)
  universal : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (.of k)),
    Function.Bijective (fun x : OverHom t q => fun i => overComp x (proj i))

namespace SchemeProduct

variable {p q} (D : SchemeProduct p q) {T : Scheme.{0}} (t : T ⟶ Spec (.of k))

def coordinates : OverHom t q ≃ ∀ i, OverHom t (p i) :=
  Equiv.ofBijective _ (D.universal t)

def lift (a : ∀ i, OverHom t (p i)) : OverHom t q :=
  (D.coordinates t).symm a

@[reassoc]
theorem lift_proj (a : ∀ i, OverHom t (p i)) (i : I) :
    (D.lift t a).val ≫ (D.proj i).val = (a i).val :=
  congrArg Subtype.val (congrFun ((D.coordinates t).apply_symm_apply a) i)

theorem hom_ext {u v : OverHom t q}
    (h : ∀ i, u.val ≫ (D.proj i).val = v.val ≫ (D.proj i).val) : u = v :=
  (D.universal t).1 (funext fun i => Subtype.ext (h i))

def fan : Fan (fun i => Over.mk (p i)) :=
  Fan.mk (Over.mk q) fun i => Over.homMk (D.proj i).val (D.proj i).property

def isLimit : IsLimit D.fan := by
  let z (s : Fan (fun i => Over.mk (p i))) (i : I) : OverHom s.pt.hom (p i) :=
    ⟨(s.proj i).left, Over.w _⟩
  refine Fan.IsLimit.mk _ (fun s => Over.homMk (D.lift s.pt.hom (z s)).val
    (D.lift s.pt.hom (z s)).property) ?_ ?_
  · intro s i
    exact Over.OverMorphism.ext (D.lift_proj s.pt.hom (z s) i)
  · intro s m hm
    apply Over.OverMorphism.ext
    have H : (⟨m.left,Over.w m⟩ : OverHom s.pt.hom q) = D.lift s.pt.hom (z s) := by
      apply D.hom_ext
      intro i
      rw [D.lift_proj]
      exact congrArg (fun u => u.left) (hm i)
    exact congrArg Subtype.val H

def ofLimit (c : Fan (fun i => Over.mk (p i))) (h : IsLimit c) :
    SchemeProduct p c.pt.hom where
  proj i := ⟨(c.proj i).left,Over.w _⟩
  universal {S} s := by
    constructor
    · intro u v he
      let f (x : OverHom s c.pt.hom) : Over.mk s ⟶ c.pt := Over.homMk x.val x.property
      have hh : f u = f v := Fan.IsLimit.hom_ext h _ _ fun i =>
        Over.OverMorphism.ext (congrArg Subtype.val (congrFun he i))
      exact Subtype.ext (congrArg (fun a => a.left) hh)
    · intro w
      let g (i : I) : Over.mk s ⟶ Over.mk (p i) := Over.homMk (w i).val (w i).property
      let a := Fan.IsLimit.lift h g
      exact ⟨⟨a.left,Over.w a⟩,funext fun i => Subtype.ext
        (congrArg (fun u => u.left) (Fan.IsLimit.fac h g i))⟩

/-- Finite products of proper schemes exist and are proper, including the
empty product, used when there is a single coordinate. -/
theorem exists_proper [Finite I] (p : ∀ i, X i ⟶ Spec (.of k)) [∀ i, IsProper (p i)] :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ Spec (.of k)), IsProper q ∧ Nonempty (SchemeProduct p q) := by
  let P : MorphismProperty Scheme.{0} := @IsProper
  haveI : P.HasOfPostcompProperty P :=
    MorphismProperty.HasOfPostcompProperty.of_le P (@IsSeparated)
      (by intro A B f hf; exact hf.toIsSeparated)
  let U (i : I) : P.Over ⊤ (Spec (.of k)) := ⟨Over.mk (p i),inferInstanceAs (IsProper (p i))⟩
  let G := MorphismProperty.Over.forget P ⊤ (Spec (.of k))
  let hlim := isLimitOfHasProductOfPreservesLimit G U
  exact ⟨_,(G.obj (∏ᶜ U)).hom,(∏ᶜ U).prop,⟨ofLimit (p := p) _ hlim⟩⟩

variable (i : I) {Z : Scheme.{0}} {r : Z ⟶ Spec (.of k)}
    (E : SchemeProduct (fun j : {j // j ≠ i} => p j.val) r)

/-- Projection forgetting a single coordinate. -/
def other : OverHom q r := E.lift q fun j => D.proj j.val

@[reassoc]
theorem other_proj (j : {j // j ≠ i}) :
    (D.other i E).val ≫ (E.proj j).val = (D.proj j.val).val :=
  E.lift_proj q (fun j => D.proj j.val) j

/-- Splitting off one arbitrary coordinate gives a binary fibre product. -/
theorem split : IsPullback (D.proj i).val (D.other i E).val (p i) r := by
  classical
  refine IsPullback.mk' ((D.proj i).property.trans (D.other i E).property.symm) ?_ ?_
  · intro S u v h₁ h₂
    have huv : v ≫ q = u ≫ q := by
      rw [← (D.proj i).property,← Category.assoc,← Category.assoc,h₁]
    have e : (⟨u,rfl⟩ : OverHom (u ≫ q) q) = ⟨v,huv⟩ := by
      apply D.hom_ext
      intro j
      by_cases hj : j = i
      · subst j; exact h₁
      change u ≫ _ = v ≫ _
      rw [← D.other_proj i E ⟨j,hj⟩,← Category.assoc,← Category.assoc,h₂]
    exact congrArg Subtype.val e
  · intro S a b hab
    let x (j : I) : OverHom (a ≫ p i) (p j) := by
      by_cases hj : j = i
      · subst j; exact ⟨a,rfl⟩
      exact overComp (⟨b,hab.symm⟩ : OverHom (a ≫ p i) r) (E.proj ⟨j,hj⟩)
    let w := D.lift (a ≫ p i) x
    refine ⟨w.val,?_,?_⟩
    · rw [show w = D.lift _ _ from rfl,D.lift_proj]
      simp [x]
    have h : overComp w (D.other i E) = (⟨b,hab.symm⟩ : OverHom (a ≫ p i) r) := by
      apply E.hom_ext
      intro j
      change (w.val ≫ _) ≫ _ = b ≫ _
      rw [Category.assoc,D.other_proj,show w = D.lift _ _ from rfl,D.lift_proj]
      simp [x,j.property,overComp]
    exact congrArg Subtype.val h

end SchemeProduct
end ConjectureE.Transfer.Weil
