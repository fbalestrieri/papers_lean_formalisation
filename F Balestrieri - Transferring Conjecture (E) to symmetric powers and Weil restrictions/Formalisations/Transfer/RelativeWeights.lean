import Transfer.WeilExtension

/-! Weighted sums on geometric fibres. The weights on a cycle are its
coefficients, so this construction retains the lengths of local rings. -/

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

variable (p : Z ⟶ Spec (.of K)) [IsProper p] [IsAlgClosed K]

theorem closed_bijective : Function.Bijective (closed (Ω := K) p) := by
  constructor
  · intro a b h
    obtain ⟨g, hg⟩ := conjugate p a b h
    have hi : Weil.fieldMap g.toAlgHom = 𝟙 _ := by
      rw [Subsingleton.elim g 1]
      exact Spec.map_id _
    exact Subtype.ext (by rwa [hi, Category.id_comp] at hg)
  · intro x
    letI : Algebra K (Z.residueField x.val) := (residueMap p x.val).toAlgebra
    letI : Module.Finite K (Z.residueField x.val) := residueMap_finite p x
    let a := fromEmbedding (Ω := K) p x IsAlgClosed.lift
    exact ⟨a.val, a.property⟩

def sections : Points p K ≃ ClosedPoint Z := Equiv.ofBijective _ (closed_bijective p)

omit [IsAlgClosed K] in
theorem section_closed (s : Points p K) : IsClosedImmersion s.val := by
  haveI : IsClosedImmersion (s.val ≫ p) := by rw [s.property, toBase_self]; infer_instance
  exact IsClosedImmersion.of_comp _ p

theorem section_cycle (s : Points p K) :
    letI := LocallyOfFiniteType.jacobsonSpace p
    letI := section_closed p s
    push s.val (point (specPoint K)) = point (closed p s) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := section_closed p s
  rw [push_eq_pushforward]
  change ZeroCycles.pushforward s.val (ZeroCycles.point (specPoint K)) = _
  rw [ZeroCycles.pushforward_point,
    ZeroCycles.Localization.multiplicity_closedImmersion, one_smul]
  exact congrArg point (Subtype.ext (congrArg (fun u => s.val u) (Subsingleton.elim _ _)))

def weighted (w : (Spec (.of K) ⟶ Z) → ℤ) : ZeroCycle Z →+ ℤ :=
  FreeAbelianGroup.lift fun x => w (((sections p).symm x).val)

theorem weighted_section (w : (Spec (.of K) ⟶ Z) → ℤ) (s : Points p K) :
    weighted p w (point (closed p s)) = w s.val := by
  change FreeAbelianGroup.lift _ (FreeAbelianGroup.of ((sections p) s)) = _
  rw [FreeAbelianGroup.lift_apply_of, Equiv.symm_apply_apply]

theorem section_induction {P : ZeroCycle Z → Prop} (z : ZeroCycle Z) (hz : P 0)
    (hp : ∀ s : Points p K, P (point (closed p s)))
    (ha : ∀ x y, P x → P y → P (x+y)) (hn : ∀ x, P x → P (-x)) : P z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact hz
  | of x =>
    obtain ⟨s, rfl⟩ := (closed_bijective p).surjective x
    exact hp s
  | add x y hx hy => exact ha x y hx hy
  | neg x hx => exact hn _ hx

variable (q : Y ⟶ Spec (.of K)) [IsProper q]

theorem weighted_push (g : Z ⟶ Y) [LocallyOfFiniteType g] (h : g ≫ q = p)
    (w : (Spec (.of K) ⟶ Y) → ℤ) (z : ZeroCycle Z) :
    letI := LocallyOfFiniteType.jacobsonSpace q
    weighted q w (push g z) = weighted p (fun a => w (a ≫ g)) z := by
  letI := LocallyOfFiniteType.jacobsonSpace q
  letI := LocallyOfFiniteType.jacobsonSpace p
  refine section_induction p (P := fun z => weighted q w (push g z) =
    weighted p (fun a => w (a ≫ g)) z) z (by simp) ?_ (fun _ _ hx hy => by dsimp only at hx hy ⊢; rw [map_add, map_add, hx, hy,
    map_add]) (fun _ hx => by dsimp only at hx ⊢; rw [map_neg, map_neg, hx, map_neg])
  intro s
  letI := section_closed p s
  let a : Points q K := ⟨s.val ≫ g, by rw [Category.assoc, h, s.property]⟩
  rw [weighted_section, ← section_cycle p, ← push_comp, section_cycle q a, weighted_section]

open Classical in
theorem weighted_indicator (s : Points p K) (z : ZeroCycle Z) :
    weighted p (fun a => if a = s.val then 1 else 0) z = value z s.val := by
  rw [value_closed p _ s]
  refine section_induction p (P := fun z => weighted p (fun a => if a = s.val then 1 else 0) z =
    FreeAbelianGroup.coeff (closed p s) z) z (by simp) ?_ (fun _ _ hx hy => by dsimp only at hx hy ⊢; rw [map_add, hx, hy, map_add])
    (fun _ hx => by dsimp only at hx ⊢; rw [map_neg, hx, map_neg])
  intro a
  rw [weighted_section, coeff_point]
  simp only [← Subtype.ext_iff, (closed_bijective p).injective.eq_iff]

end ConjectureE.Transfer.Weil.Relative
