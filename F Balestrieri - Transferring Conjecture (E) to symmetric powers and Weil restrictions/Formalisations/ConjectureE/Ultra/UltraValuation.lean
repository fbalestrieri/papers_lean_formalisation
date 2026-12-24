import ConjectureE.Ultra.UltraHenselian
import Mathlib.RingTheory.Valuation.ValuationRing

/-! # Valuation rings and their fraction fields in ultraproducts -/

open Filter
namespace ConjectureE.Ultra
noncomputable section

variable {ι : Type} (U : Ultrafilter ι) (R : ι → Type) [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)]

instance domain : IsDomain (Product U R) := by
  haveI : NoZeroDivisors (Product U R) := by
    constructor
    intro x y
    obtain ⟨x,rfl⟩ := onto U R x
    obtain ⟨y,rfl⟩ := onto U R y
    rw [← map_mul,zero_iff,zero_iff,zero_iff,← Ultrafilter.eventually_or]
    exact fun h => h.mono fun i e => mul_eq_zero.mp e
  exact NoZeroDivisors.to_isDomain _

instance valuation [∀ i, ValuationRing (R i)] : ValuationRing (Product U R) where
  cond' x y := by
    obtain ⟨x,rfl⟩ := onto U R x
    obtain ⟨y,rfl⟩ := onto U R y
    choose z hz using fun i => ValuationRing.cond (x i) (y i)
    refine ⟨mk U R z,?_⟩
    rw [← map_mul,← map_mul,eq_iff,eq_iff,← Ultrafilter.eventually_or]
    exact Eventually.of_forall hz

variable (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra (R i) (K i)]
    [∀ i, IsFractionRing (R i) (K i)]

theorem fraction [Algebra (Product U R) (Product U K)]
    (alg : algebraMap (Product U R) (Product U K) =
      map U (fun i => algebraMap (R i) (K i))) :
    IsFractionRing (Product U R) (Product U K) := by
  haveI : FaithfulSMul (Product U R) (Product U K) := by
    rw [faithfulSMul_iff_algebraMap_injective,alg]
    exact map_injective U _ (fun i => IsFractionRing.injective _ _)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨z,rfl⟩ := onto U K z
  choose x y hy he using fun i => IsFractionRing.div_surjective (R i) (z i)
  have hn : ∀ i, algebraMap (R i) (K i) (y i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective (R i) (K i))).mpr
      (nonZeroDivisors.ne_zero (hy i))
  refine ⟨mk U R x,mk U R y,?_⟩
  rw [alg,map_mk,map_mk,eq_div_iff ((nonzero_iff U K).mpr (Eventually.of_forall hn)),
    ← map_mul,eq_iff]
  exact Eventually.of_forall fun i => (eq_div_iff (hn i)).mp (he i).symm

/-- A fixed coefficient field maps to the ultraproduct of the integer
rings as soon as each coefficient is integral almost everywhere. -/
theorem integral_base {k : Type} [Field k] (j : ∀ i, k →+* K i)
    (h : ∀ a, ∀ᶠ i in U, j i a ∈ (algebraMap (R i) (K i)).range) :
    ∃ b : k →+* Product U R, (map U (fun i => algebraMap (R i) (K i))).comp b =
      assemble U j := by
  let f := map U (fun i => algebraMap (R i) (K i))
  have hf : Function.Injective f := map_injective U _ fun i => IsFractionRing.injective _ _
  have into (a : k) : assemble U j a ∈ f.range := by
    obtain ⟨x,hx⟩ := choose_eventually U (p := fun i (r : R i) =>
      algebraMap (R i) (K i) r = j i a) (h a)
    exact ⟨mk U R x,(eq_iff U K).mpr hx⟩
  let g := (assemble U j).codRestrict f.range into
  let e := RingEquiv.ofLeftInverse (f := f) (Function.leftInverse_invFun hf)
  refine ⟨e.symm.toRingHom.comp g, RingHom.ext fun a => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (g a))

end
end ConjectureE.Ultra
