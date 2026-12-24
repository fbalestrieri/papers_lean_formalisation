import ConjectureEGeometry.ChowStalkNormBranches
import ConjectureEGeometry.ChowNormalizationBranches

/-! # Norms on all primes above a closed point

The quotients by the numerator and denominator may have different supports.
Both length formulas are expanded onto the same finite set of points of the
original finite algebra over the local base. -/

open AlgebraicGeometry CategoryTheory IsLocalRing
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
universe u v w
set_option backward.isDefEq.respectTransparency false

variable {B : Type v} [CommRing B]
private def quotientPoint (I : Ideal B) (m : MaximalSpectrum (B ⧸ I)) : MaximalSpectrum B :=
  ⟨overPoint B I m, inferInstance⟩

private theorem quotientPoint_injective (I : Ideal B) : Function.Injective (quotientPoint I) := by
  intro a b h
  apply MaximalSpectrum.ext
  apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  exact congrArg MaximalSpectrum.asIdeal h

private theorem in_quotientPoint_range (I : Ideal B) (m : MaximalSpectrum B) (h : I ≤ m.asIdeal) :
    m ∈ Set.range (quotientPoint I) := by
  let q := Ideal.Quotient.mk I
  have comap : (m.asIdeal.map q).comap q = m.asIdeal := by
    rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective]
    apply sup_eq_left.mpr
    change RingHom.ker (Ideal.Quotient.mk I) ≤ m.asIdeal
    simpa using h
  have max : (m.asIdeal.map q).IsMaximal := by
    apply (Ideal.map_eq_top_or_isMaximal_of_surjective q Ideal.Quotient.mk_surjective m.isMaximal).resolve_left
    intro eq
    rw [eq,Ideal.comap_top] at comap
    exact m.isMaximal.ne_top comap.symm
  exact ⟨⟨_, max⟩, MaximalSpectrum.ext comap⟩

variable (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [IsLocalRing A] (B : Type v) [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]

/-- The order on the original source algebra, at a maximal ideal. -/
def branchOrder (m : MaximalSpectrum B) (b : B) : ℕ :=
  (Ring.ord (Localization.AtPrime m.asIdeal) (algebraMap B _ b)).toNat

/-- The length of B/b is the sum over all maximal ideals of B, including
those outside the zero scheme of b, which contribute zero. -/
theorem length_toNat_all_branches [Fintype (MaximalSpectrum B)] (b : B) (hb : b ≠ 0) :
    (Module.length A (B ⧸ Ideal.span {b})).toNat =
      ∑ m : MaximalSpectrum B, branchOrder B m b * (maximalIdeal A).inertiaDeg m.asIdeal := by
  classical
  let I := Ideal.span {b}
  have finiteLength := finiteLength_section A B b hb
  haveI : IsArtinianRing (B ⧸ I) := by
    haveI := (isFiniteLength_iff_isNoetherian_isArtinian.mp finiteLength).2
    exact isArtinian_of_tower A inferInstance
  letI : Fintype (MaximalSpectrum (B ⧸ I)) := Fintype.ofFinite _
  let w (m : MaximalSpectrum B) := Ring.ord (Localization.AtPrime m.asIdeal) (algebraMap B _ b) *
    ((maximalIdeal A).inertiaDeg m.asIdeal : ℕ∞)
  have total : Module.length A (B ⧸ I) = ∑ m : MaximalSpectrum (B ⧸ I), w (quotientPoint I m) :=
    length_eq_sectionOrders A B b hb
  have eq : Module.length A (B ⧸ I) = ∑ m : MaximalSpectrum B, w m := by
    rw [total]
    apply Fintype.sum_of_injective (quotientPoint I) (quotientPoint_injective I)
    · intro m hm
      have ne : b ∉ m.asIdeal := fun h => hm (in_quotientPoint_range I m ((Ideal.span_singleton_le_iff_mem _).mpr h))
      have unit := (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m.asIdeal) m.asIdeal b).mpr ne
      simp [w,Ring.ord_of_isUnit unit]
    · intro i; rfl
  have finite := (Module.length_ne_top_iff.mpr finiteLength)
  change (Module.length A (B ⧸ I)).toNat = _
  rw [eq, ENat.toNat_sum (ENat.sum_ne_top.mp (eq ▸ finite))]
  simp [w, branchOrder]

/-- Transport the length definition of order across a ring isomorphism. -/
theorem ord_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (a : R) :
    Ring.ord S (e a) = Ring.ord R a := by
  let I := Ideal.span {a}
  let J := Ideal.span {e a}
  have he : J = I.map e.toRingHom := by simp [I,J,Ideal.map_span]
  let q := Ideal.quotientEquiv I J e he
  change Module.length S (S ⧸ J) = Module.length R (R ⧸ I)
  rw [Module.length_eq_of_surjective (M := S ⧸ J) (S := S) (R := S ⧸ J) (show Function.Surjective (algebraMap S (S ⧸ J)) from Ideal.Quotient.mk_surjective),
    Module.length_eq_of_surjective (M := R ⧸ I) (S := R) (R := R ⧸ I) (show Function.Surjective (algebraMap R (R ⧸ I)) from Ideal.Quotient.mk_surjective)]
  apply WithBot.coe_injective
  rw [Module.coe_length,Module.coe_length]
  exact Order.krullDim_eq_of_orderIso (Ideal.relIsoOfBijective q.toRingHom q.bijective)

section Chart
open scoped nonZeroDivisors TensorProduct
open IsLocalization.AtPrime
universe z
variable {A₀ B₀ R T : Type u} [CommRing A₀] [CommRing B₀] [CommRing R] [CommRing T]
    [Algebra A₀ B₀] [Algebra.IsIntegral A₀ B₀] (P : Ideal A₀) [P.IsMaximal]
    [Algebra A₀ R] [IsLocalization.AtPrime R P] [IsLocalRing R] [Algebra R T]
    [Algebra.IsIntegral R T] [Algebra B₀ T] [IsLocalization (Algebra.algebraMapSubmonoid B₀ P.primeCompl) T]
    [Algebra A₀ T] [IsScalarTower A₀ B₀ T] [IsScalarTower A₀ R T]

/-- The order on the two successive localizations above P agrees with the
order directly in the localization of B at its original prime. -/
theorem branchOrder_primesOver (Q : P.primesOver B₀) (c : B₀) :
    branchOrder T (primesOverToBranches P R T Q) (algebraMap B₀ T c) =
      (Ring.ord (Localization.AtPrime Q.val) (algebraMap B₀ _ c)).toNat := by
  let m := primesOverToBranches P R T Q
  let S := Localization.AtPrime m.asIdeal
  have under : m.asIdeal.comap (algebraMap B₀ T) = Q.val :=
    under_map_of_isMaximal B₀ P T Q.val
  haveI : IsLocalization.AtPrime S Q.val := by
    have shift {P Q : Ideal B₀} [P.IsPrime] [Q.IsPrime] (h : P = Q) (hc : IsLocalization.AtPrime S P) :
        IsLocalization.AtPrime S Q := by cases h; exact hc
    apply shift under
    exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Algebra.algebraMapSubmonoid B₀ P.primeCompl) S m.asIdeal
  let e := IsLocalization.algEquiv Q.val.primeCompl (Localization.AtPrime Q.val) S
  have eq := ord_ringEquiv e.toRingEquiv (algebraMap B₀ (Localization.AtPrime Q.val) c)
  rw [show e.toRingEquiv (algebraMap B₀ (Localization.AtPrime Q.val) c) = algebraMap B₀ S c from e.commutes c,
    IsScalarTower.algebraMap_apply B₀ T S] at eq
  exact congrArg ENat.toNat eq

end Chart

section Norm
open scoped nonZeroDivisors TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {k A₀ B₀ F : Type u} [Field k] [char : CharZero k] [CommRing A₀] [IsDomain A₀]
    [CommRing B₀] [IsDomain B₀] [Algebra A₀ B₀] [Module.Finite A₀ B₀]
    (C : PrincipalOrders.Curve.{u}) (p : C.scheme ⟶ Spec (.of k)) [loc : LocallyOfFiniteType p] (x : C.scheme)
local notation "R" => C.scheme.presheaf.stalk x
local notation "K" => C.scheme.functionField

include p loc char in
/-- The order at x of the function-field norm equals the sum over all primes
of the affine source algebra B lying above the affine prime P of x. The
finite algebra over the base stalk is constructed by localizing B over P. -/
theorem curve_norm_order_eq_primeSum (P : Ideal A₀) [P.IsMaximal] [Fintype (P.primesOver B₀)]
    [Algebra A₀ R] [IsLocalization.AtPrime R P] [Algebra A₀ K] [IsFractionRing A₀ K]
    [IsScalarTower A₀ R K] [Field F] [Algebra B₀ F] [IsFractionRing B₀ F] [Algebra A₀ F]
    [Algebra K F] [FiniteDimensional K F] [IsScalarTower A₀ K F] [IsScalarTower A₀ B₀ F]
    (f : Fˣ) (a b : B₀) (ha : a ≠ 0) (hb : b ≠ 0) (rep : f.val = algebraMap B₀ F a / algebraMap B₀ F b) :
    PrincipalOrders.order C x (Units.map (Algebra.norm K) f) =
      ∑ Q : P.primesOver B₀, (((Ring.ord (Localization.AtPrime Q.val) (algebraMap B₀ _ a)).toNat : ℤ) -
        ((Ring.ord (Localization.AtPrime Q.val) (algebraMap B₀ _ b)).toNat : ℤ)) * (P.inertiaDeg Q.val : ℤ) := by
  classical
  let T := R ⊗[A₀] B₀
  letI : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  haveI : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A₀ R F := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap A₀ F r = algebraMap K F (algebraMap R K (algebraMap A₀ R r))
    rw [← IsScalarTower.algebraMap_apply A₀ R K, ← IsScalarTower.algebraMap_apply A₀ K F]
  let lift : T →ₐ[R] F := Algebra.TensorProduct.lift (Algebra.ofId R F) (IsScalarTower.toAlgHom A₀ B₀ F) (fun _ _ => Commute.all _ _)
  letI : Algebra T F := lift.toRingHom.toAlgebra
  haveI : IsScalarTower R T F := IsScalarTower.of_algebraMap_eq fun r => (lift.commutes r).symm
  haveI : IsScalarTower B₀ T F := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap B₀ F c = algebraMap R F 1 * algebraMap B₀ F c
    rw [map_one,one_mul]
  let M := Algebra.algebraMapSubmonoid B₀ P.primeCompl
  have inj : Function.Injective (algebraMap A₀ B₀) := by
    intro r s h
    apply IsFractionRing.injective A₀ K
    apply (algebraMap K F).injective
    rw [← IsScalarTower.algebraMap_apply A₀ K F, ← IsScalarTower.algebraMap_apply A₀ K F,
      IsScalarTower.algebraMap_apply A₀ B₀ F r, IsScalarTower.algebraMap_apply A₀ B₀ F s, h]
  have hm : M ≤ B₀⁰ := map_le_nonZeroDivisors_of_injective _ inj P.primeCompl_le_nonZeroDivisors
  haveI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hm
  haveI : IsFractionRing T F := IsFractionRing.isFractionRing_of_isLocalization M T F hm
  let e := primesOverToBranches (B := B₀) P R T
  letI : Fintype (MaximalSpectrum T) := Fintype.ofEquiv _ e
  have nonzero (c : B₀) (h : c ≠ 0) : algebraMap B₀ T c ≠ 0 := (IsLocalization.to_map_eq_zero_iff T hm).not.mpr h
  have frac : f.val = algebraMap T F (algebraMap B₀ T a) / algebraMap T F (algebraMap B₀ T b) := by
    simpa only [← IsScalarTower.algebraMap_apply] using rep
  rw [curve_order_norm_of_div C p x T F f _ _ (nonzero a ha) (nonzero b hb) frac,
    length_toNat_all_branches R T _ (nonzero a ha), length_toNat_all_branches R T _ (nonzero b hb),
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro Q _
  simp only [e, Nat.cast_mul, branchOrder_primesOver, primesOverToBranches_inertia, sub_mul]

end Norm

end
end ConjectureEGeometry.ChowFiniteOrder
