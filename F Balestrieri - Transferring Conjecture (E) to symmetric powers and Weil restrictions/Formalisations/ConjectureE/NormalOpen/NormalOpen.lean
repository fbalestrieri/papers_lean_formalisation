import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! # The normalization of a principal open -/

open scoped nonZeroDivisors
namespace ConjectureE.NormalOpen
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] (L : Type) [Field L] [Algebra R L] (r : R)

/-- Elements integral after inverting a power of the chosen base element. -/
def chart : Subalgebra R L where
  carrier := {x | ∃ n : ℕ, IsIntegral R ((algebraMap R L r)^n * x)}
  algebraMap_mem' x := ⟨0,by rw [pow_zero,one_mul]; exact isIntegral_algebraMap⟩
  zero_mem' := ⟨0,by rw [mul_zero]; exact isIntegral_zero⟩
  one_mem' := ⟨0,by rw [pow_zero,one_mul]; exact isIntegral_one⟩
  mul_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨n+m,by rw [pow_add,mul_mul_mul_comm]; exact hn.mul hm⟩
  add_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨n+m,?_⟩
    rw [mul_add,pow_add, mul_assoc _ _ y,mul_comm _ (_ ^ m),mul_assoc _ _ x]
    exact ((isIntegral_algebraMap.pow _).mul hn).add ((isIntegral_algebraMap.pow _).mul hm)

theorem mem {x : L} (h : IsIntegral R x) : x ∈ chart L r :=
  ⟨0,by rw [pow_zero,one_mul]; exact h⟩

theorem mem_mono {s : R} (h : r ∣ s) : chart L r ≤ chart L s := by
  rintro x ⟨n,hn⟩
  obtain ⟨u,rfl⟩ := h
  refine ⟨n,?_⟩
  rw [map_mul,mul_pow,mul_comm _ (_ ^ n),mul_assoc]
  exact (isIntegral_algebraMap.pow _).mul hn

theorem unit [IsDomain R] [FaithfulSMul R L] (h : r ≠ 0) : IsUnit (algebraMap R (chart L r) r) := by
  have he := (map_ne_zero_iff (algebraMap R L) (FaithfulSMul.algebraMap_injective R L)).mpr h
  let x : chart L r := ⟨(algebraMap R L r)⁻¹,1,by
    rw [pow_one,mul_inv_cancel₀ he]; exact isIntegral_one⟩
  exact IsUnit.of_mul_eq_one x (Subtype.ext (mul_inv_cancel₀ he))

abbrev base : integralClosure R L →ₐ[R] chart L r :=
  Subalgebra.inclusion (fun _ hx => mem L r hx)

local instance baseAlgebra : Algebra (integralClosure R L) (chart L r) :=
  (base L r).toRingHom.toAlgebra

local instance chartScalars : IsScalarTower R (integralClosure R L) (chart L r) :=
  IsScalarTower.of_algebraMap_eq' (base L r).comp_algebraMap.symm

theorem away [IsDomain R] [FaithfulSMul R L] (h : r ≠ 0) :
    IsLocalization.Away (algebraMap R (integralClosure R L) r) (chart L r) := by
  apply IsLocalization.Away.mk
  · rw [← IsScalarTower.algebraMap_apply]; exact unit L r h
  · rintro ⟨x,n,hn⟩
    refine ⟨n,⟨_,hn⟩,Subtype.ext ?_⟩
    exact mul_comm _ _
  intro x y he
  have eq : x = y := Subtype.ext (congrArg (fun z : chart L r => z.val) he)
  exact ⟨0,by rw [eq]⟩

theorem integral_over {S : Type} [CommRing S] [Algebra R S] [Algebra S (chart L r)]
    [IsScalarTower R S (chart L r)] (h : IsUnit (algebraMap R S r)) :
    Algebra.IsIntegral S (chart L r) := by
  constructor
  intro x
  obtain ⟨n,hn⟩ := x.property
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (h.pow n)
  have he : algebraMap S (chart L r) u * algebraMap R (chart L r) r ^ n = 1 := by
    rw [IsScalarTower.algebraMap_apply R S (chart L r),← map_pow,← map_mul,mul_comm,hu,map_one]
  have hi : IsIntegral R (algebraMap R (chart L r) r ^ n * x) := by
    apply (isIntegral_algHom_iff (chart L r).val Subtype.val_injective).mp
    rw [map_mul,map_pow,AlgHom.commutes]
    exact hn
  apply IsIntegral.of_mul_unit he
  rw [mul_comm]
  exact hi.tower_top

variable [IsDomain R] [FaithfulSMul R L] [Algebra.IsAlgebraic R L]

omit [IsDomain R] in
theorem fractions : IsFractionRing (chart L r) L := by
  haveI : FaithfulSMul (chart L r) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,ha,hi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) x).exists_integral_multiple
  refine ⟨⟨_,mem L r hi⟩,algebraMap R (chart L r) a,?_⟩
  change x = (a • x) / algebraMap R L a
  rw [Algebra.smul_def,mul_comm,mul_div_cancel_right₀ _ (by
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R L)).mpr ha)]

omit [FaithfulSMul R L] in
theorem enough (s : Set L) (hs : s.Finite) :
    ∃ r : R, r ≠ 0 ∧ s ⊆ chart L r := by
  classical
  haveI := hs.fintype
  choose a ha hi using fun x : s =>
    (Algebra.IsAlgebraic.isAlgebraic (R := R) x.val).exists_integral_multiple
  refine ⟨∏ x, a x,Finset.prod_ne_zero_iff.mpr (fun x _ => ha x),fun x hx => ?_⟩
  apply mem_mono L (a ⟨x,hx⟩) (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  exact ⟨1,by rw [pow_one,← Algebra.smul_def]; exact hi ⟨x,hx⟩⟩

end
end ConjectureE.NormalOpen
