import ConjectureE.Ultra.IntegralSquares

/-! # Specialisation in a finitely generated algebra -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F A L : Type} [Field F] [CommRing A] [Algebra F A] [Field L] [Algebra F L]

def DensePoints (F A : Type) [Field F] [CommRing A] [Algebra F A] :=
  ∀ w : A, w ≠ 0 → ∃ f : A →ₐ[F] F, f w ≠ 0

theorem specialization [Algebra.FiniteType F A] {B : Type} [CommRing B] [IsDomain B]
    [Algebra F B] [Algebra B L] [IsScalarTower F B L] [IsFractionRing B L]
    (points : DensePoints F B) (f : A →ₐ[F] L) (hf : Function.Injective f) :
    DensePoints F A := by
  classical
  intro w hw
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := F) (A := A)
  choose u v hv he using fun a => IsFractionRing.div_surjective B (f a)
  have hu : u w ≠ 0 := by
    intro h
    apply (map_ne_zero_iff f hf).mpr hw
    rw [← he,h,map_zero,zero_div]
  obtain ⟨g,hg⟩ := points (u w * ∏ a ∈ s, v a)
    (mul_ne_zero hu (Finset.prod_ne_zero_iff.mpr (fun a _ => nonZeroDivisors.ne_zero (hv a))))
  rw [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at hg
  obtain ⟨hu',hw'⟩ := hg
  let M : Submonoid B :=
    { carrier := { b | g b ≠ 0 }
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        change g (x * y) ≠ 0
        rw [map_mul]
        exact mul_ne_zero hx hy }
  let T := Localization M
  have hg : ∀ y : M, IsUnit (g.toRingHom y) := fun y => isUnit_iff_ne_zero.mpr y.property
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
    have ha : a ∈ Algebra.adjoin F (↑s : Set A) := by rw [hs]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      let y : M := ⟨v a,hw' a ha⟩
      refine ⟨IsLocalization.mk' T (u a) y,(IsLocalization.lift_mk'_spec hl _ _ _).mpr ?_⟩
      rw [mul_comm]
      exact (div_eq_iff (hl y).ne_zero).mp (he a)
    | algebraMap a =>
      refine ⟨algebraMap B T (algebraMap F B a),?_⟩
      rw [AlgHom.commutes,IsScalarTower.algebraMap_apply F B L]
      exact IsLocalization.lift_eq hl _
    | add a b _ _ h k => rw [map_add]; exact j.range.add_mem h k
    | mul a b _ _ h k => rw [map_mul]; exact j.range.mul_mem h k
  let e := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ hxy => hj (congrArg Subtype.val hxy),j.rangeRestrict_surjective⟩
  let t := e.symm.toRingHom.comp (f.toRingHom.codRestrict j.range H)
  have ht (a) : j (t a) = f a := congrArg Subtype.val (e.apply_symm_apply ⟨f a,H a⟩)
  let φ : T →+* F := IsLocalization.lift hg
  have hc (a : F) : t (algebraMap F A a) = algebraMap B T (algebraMap F B a) := by
    apply hj
    rw [ht,AlgHom.commutes,IsScalarTower.algebraMap_apply F B L]
    exact (IsLocalization.lift_eq hl _).symm
  have hφ (x : B) : φ (algebraMap B T x) = g x := IsLocalization.lift_eq hg _
  refine ⟨⟨φ.comp t,fun a => by
    change φ (t (algebraMap F A a)) = _
    rw [hc,hφ,AlgHom.commutes]⟩,?_⟩
  have heq : t w * algebraMap B T (v w) = algebraMap B T (u w) := by
    apply hj
    rw [map_mul,ht,show j (algebraMap B T (v w)) = _ from IsLocalization.lift_eq hl _,
      show j (algebraMap B T (u w)) = _ from IsLocalization.lift_eq hl _]
    exact ((div_eq_iff ((map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero (hv w)))).mp
      (he w)).symm
  intro hz
  change φ (t w) = 0 at hz
  apply hu'
  rw [← hφ,← heq,map_mul,hz,zero_mul]

end
end ConjectureE.Ultra
