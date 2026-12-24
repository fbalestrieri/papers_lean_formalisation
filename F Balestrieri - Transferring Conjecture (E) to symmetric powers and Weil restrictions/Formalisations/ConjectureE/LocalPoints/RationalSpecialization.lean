import ConjectureE.LocalPoints.PlaneModel

/-! # Specializing finitely generated rational algebras at a plane point -/

open Filter Polynomial
open scoped nonZeroDivisors
namespace ConjectureE.LocalPoints
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {B : Type} [CommRing B] [IsDomain B]
variable {L K : Type} [Field L] [CharZero L] [Field K] [CharZero K]
variable {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]

/-- Factor a homomorphism through a subring presented by an injection. -/
theorem ring_factor {A T : Type} [CommRing A] [CommRing T] {C : Type} [CommRing C]
    (j : T →+* C) (hj : Function.Injective j) (f : A →+* C)
    (h : ∀ a, f a ∈ j.range) : Nonempty (A →+* T) := by
  let e := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ hxy => hj (congrArg Subtype.val hxy),j.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (f.codRestrict j.range h)⟩

/-- Preimages of affine coordinates at the generic point can all be
evaluated whenever one product of denominators stays nonzero. -/
theorem specialization (B : Type) [CommRing B] [IsDomain B]
    [Algebra B L] [IsFractionRing B L] (f : A →+* L) :
    ∃ w : B, w ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (g : B →+* K),
      g w ≠ 0 → Nonempty (A →+* K) := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℚ) (A := A)
  choose u v hv he using fun a => IsFractionRing.div_surjective B (f a)
  refine ⟨∏ a ∈ s, v a, Finset.prod_ne_zero_iff.mpr (fun a _ =>
    nonZeroDivisors.ne_zero (hv a)),?_⟩
  intro K _ _ g hw
  rw [map_prod,Finset.prod_ne_zero_iff] at hw
  let M : Submonoid B :=
    { carrier := { b | g b ≠ 0 }
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        change g (x * y) ≠ 0
        rw [map_mul]
        exact mul_ne_zero hx hy }
  let T := Localization M
  have hg : ∀ y : M, IsUnit (g y) := fun y => isUnit_iff_ne_zero.mpr y.property
  have hm : M ≤ B⁰ := fun b hb => mem_nonZeroDivisors_iff_ne_zero.mpr <| by
    intro h
    exact (show g b ≠ 0 from hb) (by rw [h,map_zero])
  have hi := IsFractionRing.injective B L
  have hl : ∀ y : M, IsUnit (algebraMap B L y) := fun y => isUnit_iff_ne_zero.mpr <|
    (map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero (hm y.property))
  let j : T →+* L := IsLocalization.lift hl
  have hj : Function.Injective j := (IsLocalization.lift_injective_iff hl).mpr <|
    fun _ _ => (IsLocalization.injective T hm).eq_iff.trans hi.eq_iff.symm
  have H (a : A) : f a ∈ j.range := by
    have ha : a ∈ Algebra.adjoin ℚ (↑s : Set A) := by rw [hs]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      let y : M := ⟨v a,hw a ha⟩
      refine ⟨IsLocalization.mk' T (u a) y,(IsLocalization.lift_mk'_spec hl _ _ _).mpr ?_⟩
      rw [mul_comm]
      exact (div_eq_iff (hl y).ne_zero).mp (he a)
    | algebraMap q =>
      have hn : g (q.den : B) ≠ 0 := by rw [map_natCast]; exact_mod_cast q.den_ne_zero
      let y : M := ⟨(q.den : B),hn⟩
      refine ⟨IsLocalization.mk' T (q.num : B) y,(IsLocalization.lift_mk'_spec hl _ _ _).mpr ?_⟩
      rw [RingHom.map_rat_algebraMap,eq_ratCast,Rat.cast_def,mul_comm]
      change _ = _ * algebraMap B L (q.den : B)
      rw [map_natCast,map_intCast,div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]
    | add a b _ _ h k => rw [map_add]; exact j.range.add_mem h k
    | mul a b _ _ h k => rw [map_mul]; exact j.range.mul_mem h k
  obtain ⟨φ⟩ := ring_factor j hj f H
  exact ⟨(IsLocalization.lift hg).comp φ⟩

/-- An affine chart with this function field has a point over every
sufficiently large prime completion. -/
theorem affine_line_finite (A L : Type) [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    [IsDomain A] [Algebra ℚ[X] A] [FaithfulSMul ℚ[X] A] [Module.Finite ℚ[X] A]
    [Field L] [CharZero L] [Algebra A L] [IsFractionRing A L]
    (ground : Plane.GroundConstants L) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Nonempty (A →+* ℚ_[p]) := by
  obtain ⟨_,S,hS,⟨b⟩⟩ := plane_model A L
  obtain ⟨w,hw,hg⟩ := specialization S (algebraMap A L)
  filter_upwards [Plane.local_points b (algebraMap S L) (IsFractionRing.injective S L) ground hw]
    with p hp
  intro inst
  obtain ⟨g,hg'⟩ := hp
  exact hg _ g hg'

end
end ConjectureE.LocalPoints
