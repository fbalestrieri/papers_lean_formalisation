import Transfer.RelativeWeights
import Transfer.RelativeMoving

/-! The fundamental cycle of a product of finite geometric fibres.
The proof cuts by one section at a time, so it includes ramification. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveWeil
open ConjectureEGeometry.FlatCurvePullback ConjectureEGeometry.EtaleCurvePullback
open ConjectureE.ZeroCycle
open scoped Polynomial
open scoped TensorProduct
noncomputable section

namespace ConjectureE.Transfer.Weil.Relative

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {Z D Y T S U : Scheme.{0}}

variable (p : Z ⟶ Spec (.of K)) [IsFinite p] [IsAlgClosed K]

def mass (w : (Spec (.of K) ⟶ Z) → ℤ) : ℤ :=
  weighted p w (pullCycles p (point (specPoint K)))

theorem weighted_eq (w v : (Spec (.of K) ⟶ Z) → ℤ) (c : ℤ)
    (h : ∀ s : Points p K, w s.val = c * v s.val) (z : ZeroCycle Z) :
    weighted p w z = c * weighted p v z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    obtain ⟨s, rfl⟩ := (closed_bijective p).surjective x
    change weighted p w (point (closed p s)) = c * weighted p v (point (closed p s))
    rw [weighted_section, weighted_section, h]
  | neg x hx => rw [map_neg, map_neg, hx, mul_neg]
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]

theorem mass_ext {w v : (Spec (.of K) ⟶ Z) → ℤ}
    (h : ∀ s : Points p K, w s.val = v s.val) : mass p w = mass p v := by
  simpa only [one_mul] using weighted_eq p w v 1 (by simpa only [one_mul] using h)
    (pullCycles p (point (specPoint K)))

theorem mass_id (K : Type) [Field K] [IsAlgClosed K] :
    mass (𝟙 (Spec (.of K))) (fun _ => 1) = 1 := by
  let s : Points (𝟙 (Spec (.of K))) K := ⟨𝟙 _, by rw [Category.id_comp, toBase_self]⟩
  have he : specPoint K = closed (𝟙 (Spec (.of K))) s :=
    Subtype.ext (Subsingleton.elim _ _)
  have hc : pullCycles (𝟙 (Spec (.of K))) (point (specPoint K)) = point (specPoint K) := by
    letI : IsFinite (toBase K K) := finite_over_base
    have h := pull_specPoint K K
    rw [pull_congr (toBase_self K), fundamental_field] at h
    exact h
  rw [mass, hc, he, weighted_section]

variable (q : Y ⟶ Spec (.of K)) [IsFinite q] [Flat q]
local notation "m₁" => pullback.fst p q
local notation "m₂" => pullback.snd p q
local notation "r" => pullback.fst p q ≫ p

omit [Flat q] in
theorem weighted_slice (w : (Spec (.of K) ⟶ Z) → ℤ) (v : (Spec (.of K) ⟶ Y) → ℤ)
    (s : Points p K) :
    weighted (r) (fun a => w (a ≫ m₁) * v (a ≫ m₂)) (pullCycles m₁ (point (closed p s))) =
      w s.val * mass q v := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := LocallyOfFiniteType.jacobsonSpace (r)
  letI := section_closed p s
  obtain ⟨i, hi, hn, sq⟩ := section_slice (IsPullback.of_hasPullback p q).flip s.val
    (s.property.trans (toBase_self K))
  letI : IsClosedImmersion i := MorphismProperty.of_isPullback sq inferInstance
  have h : i ≫ (r) = q := by rw [pullback.condition, ← Category.assoc, hi, Category.id_comp]
  rw [← section_cycle p, push_eq_pushforward, pull_closed_push _ _ _ _ sq,
    ← push_eq_pushforward, weighted_push q _ _ h]
  apply weighted_eq
  intro a
  rw [Category.assoc, hn, ← Category.assoc, a.property.trans (toBase_self K), Category.id_comp,
    Category.assoc, hi, Category.comp_id]

theorem mass_pair (w : (Spec (.of K) ⟶ Z) → ℤ) (v : (Spec (.of K) ⟶ Y) → ℤ) :
    mass (r) (fun a => w (a ≫ m₁) * v (a ≫ m₂)) = mass p w * mass q v := by
  unfold mass
  rw [pull_comp]
  generalize pullCycles p (point (specPoint K)) = z
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    obtain ⟨s, rfl⟩ := (closed_bijective p).surjective x
    exact (weighted_slice p q w v s).trans
      (congrArg (· * mass q v) (weighted_section p w s).symm)
  | neg x hx => rw [map_neg, map_neg, map_neg, hx, neg_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_mul]

open AuxiliaryProduct

variable {n : ℕ}

theorem finite_product (B : Fin n → Over S) [∀ i, IsFinite (B i).hom] :
    IsFinite (product B).hom := property_product (@IsFinite) B (fun _ => inferInstance)

theorem flat_product (B : Fin n → Over S) [∀ i, Flat (B i).hom] :
    Flat (product B).hom := property_product (@Flat) B (fun _ => inferInstance)

attribute [local instance] finite_product flat_product

theorem mass_product (B : Fin n → Over (Spec (.of K)))
    [∀ i, IsFinite (B i).hom] [∀ i, Flat (B i).hom]
    (w : ∀ i, (Spec (.of K) ⟶ (B i).left) → ℤ) :
    mass (product B).hom
      (fun a => ∏ i, w i (a ≫ (AuxiliaryProduct.projection B i).left)) =
      ∏ i, mass (B i).hom (w i) := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero]
    exact mass_id K
  | succ n ih =>
    let C : Fin n → Over (Spec (.of K)) := fun i => B i.succ
    haveI : ∀ i, IsFinite (C i).hom := fun i => inferInstanceAs (IsFinite (B i.succ).hom)
    haveI : ∀ i, Flat (C i).hom := fun i => inferInstanceAs (Flat (B i.succ).hom)
    rw [Fin.prod_univ_succ, ← ih C (fun i => w i.succ), ← mass_pair]
    apply mass_ext
    intro a
    rw [Fin.prod_univ_succ]
    congr 1

end ConjectureE.Transfer.Weil.Relative
