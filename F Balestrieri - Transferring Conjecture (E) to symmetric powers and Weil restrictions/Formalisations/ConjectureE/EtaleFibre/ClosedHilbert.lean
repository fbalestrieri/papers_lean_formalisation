import ConjectureE.EtaleFibre.TransitiveHilbert
import ConjectureE.NormalOpen.GenericNormalization

/-! # Closed points with transitive fibre over an arbitrary variety -/

open Filter Topology
open scoped nonZeroDivisors
namespace ConjectureE.EtaleFibre
open Hilbert LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {A B : Type} [CommRing A] [CommRing B]

theorem generic_away [IsDomain A] [IsNoetherianRing A] [CharZero A] [IsDomain B]
    [Algebra A B] [Module.Finite A B] (inj : Function.Injective (algebraMap A B))
    {u : B} (hu : u ≠ 0) : ∃ a : A, a ≠ 0 ∧ u ∣ algebraMap A B a ∧
      Algebra.Etale A (Localization.Away (algebraMap A B a)) := by
  let K := FractionRing A
  let L := FractionRing B
  haveI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  haveI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((IsFractionRing.injective B L).comp inj)
  letI : Algebra K L := FractionRing.liftAlgebra A L
  haveI : FiniteDimensional K L := Module.Finite.of_isLocalization A B A⁰
  haveI : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨b,hb,et⟩ := NormalOpen.generically_etale (R := A) (B := B) K L
  obtain ⟨a,ha,hd⟩ := (Algebra.IsIntegral.isIntegral (R := A) (b*u)).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hb hu))
  exact ⟨a,ha,(dvd_mul_left _ _).trans hd,NormalOpen.etale_dvd ((dvd_mul_right _ _).trans hd) et⟩

theorem transitive_point [IsDomain A] (C : Cover A) [IsDomain C.B]
    (inj : Function.Injective (algebraMap A C.B))
    (q : A →+* ℚ) (t : TransitiveAt C q) :
    ∃ x : C.B →+* Closure, x.comp (algebraMap A C.B) = (algebraMap ℚ Closure).comp q ∧
      ∀ y : C.B →+* Closure, y.comp (algebraMap A C.B) = x.comp (algebraMap A C.B) →
        ∃ σ : Absolute, ∀ b, σ (x b) = y b := by
  let L := AlgebraicClosure (FractionRing A)
  have h : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) L]
    exact (algebraMap (FractionRing A) L).injective.comp (IsFractionRing.injective A (FractionRing A))
  haveI : Module.IsTorsionFree A L := Module.isTorsionFree_iff_algebraMap_injective.mpr h
  haveI : Module.IsTorsionFree A C.B := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  let x : Points C L := IsAlgClosed.lift
  letI := residueAlgebra q
  obtain ⟨T⟩ := rational_path h q
  let z := (pathOfIso T).transport C x
  refine ⟨z.toRingHom,RingHom.ext (fun a => z.commutes a),fun y hy => ?_⟩
  let w : Points C Closure := { y with commutes' := fun a => (DFunLike.congr_fun hy a).trans (z.commutes a) }
  exact t z w

variable {ι : Type} [Finite ι] [IsDomain B]

theorem specialize_away [Algebra (Parameters ι) B] [Module.Finite (Parameters ι) B]
    (inj : Function.Injective (algebraMap (Parameters ι) B)) {a : Parameters ι}
    (ha : a ≠ 0) (et : Algebra.Etale (Parameters ι)
      (Localization.Away (algebraMap (Parameters ι) B a))) :
    ∃ x : B →+* Closure, x (algebraMap (Parameters ι) B a) ≠ 0 ∧
      ∀ y : B →+* Closure,
        y.comp (algebraMap (Parameters ι) B) = x.comp (algebraMap (Parameters ι) B) →
        ∃ σ : Absolute, ∀ b, σ (x b) = y b := by
  let R := Parameters ι
  let M := Submonoid.powers a
  let U := Localization M
  let N := Algebra.algebraMapSubmonoid B M
  let V := Localization N
  haveI : IsDomain U := IsLocalization.isDomain_of_le_nonZeroDivisors U
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha))
  have ne : algebraMap R B a ≠ 0 := (map_ne_zero_iff _ inj).mpr ha
  have hn : N = Submonoid.powers (algebraMap R B a) := Algebra.algebraMapSubmonoid_powers a
  haveI : IsLocalization.Away (algebraMap R B a) V := by
    change IsLocalization (Submonoid.powers (algebraMap R B a)) V
    rw [← hn]
    infer_instance
  haveI : IsDomain V := IsLocalization.isDomain_of_le_nonZeroDivisors V
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ne))
  haveI : IsNoetherianRing U := IsLocalization.isNoetherianRing M U inferInstance
  haveI : Algebra.Etale R V := by
    unfold V
    rw [hn]
    exact et
  haveI : Module.Finite U V := Module.Finite.of_isLocalization R B M
  haveI : Algebra.Etale U V :=
    ⟨Algebra.FormallyEtale.localization_base M,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have hi : Function.Injective (algebraMap U V) :=
    IsLocalization.map_injective_of_injective M U V inj
  let C : Cover U := ⟨V⟩
  obtain ⟨t,ht,_,H⟩ := (transitive_at a ha C).dense ha (LocalBox.empty ι)
  obtain ⟨x,_,hx⟩ := transitive_point C hi _ (H ht)
  let z := x.comp (algebraMap B V)
  have he : IsUnit (z (algebraMap R B a)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := V) (algebraMap R B a)).map x
  refine ⟨z,he.ne_zero,fun y hy => ?_⟩
  have ey : IsUnit (y (algebraMap R B a)) := (DFunLike.congr_fun hy a).symm ▸ he
  let w : V →+* Closure := IsLocalization.Away.lift _ ey
  have comm (b : B) : w (algebraMap B V b) = y b := IsLocalization.Away.lift_eq _ ey b
  obtain ⟨σ,hσ⟩ := hx w (by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro r
    change w (algebraMap U V (algebraMap R U r)) = x (algebraMap U V (algebraMap R U r))
    rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply R B V,comm]
    exact DFunLike.congr_fun hy r)
  exact ⟨σ,fun b => (hσ (algebraMap B V b)).trans (comm b)⟩

/-- For any finite injective map of integral affine varieties over ℚ
there is a closed fibre with all geometric points conjugate. A
prescribed nonzero function upstairs can be kept nonzero. -/
theorem transitive_specialization [IsDomain A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    (j : A →+* B) (inj : Function.Injective j) (fin : j.Finite) {u : B} (hu : u ≠ 0) :
    ∃ x : B →+* Closure, x u ≠ 0 ∧
      ∀ y : B →+* Closure, y.comp j = x.comp j → ∃ σ : Absolute, ∀ b, σ (x b) = y b := by
  obtain ⟨d,f,hf,ff⟩ := exists_finite_inj_algHom_of_fg ℚ A
  let R := Parameters (Fin d)
  letI : Algebra R B := (j.comp f.toRingHom).toAlgebra
  haveI : Module.Finite R B := fin.comp (show f.toRingHom.Finite from ff)
  have hi : Function.Injective (algebraMap R B) := inj.comp hf
  obtain ⟨a,ha,hd,et⟩ := generic_away hi hu
  obtain ⟨x,hx,t⟩ := specialize_away hi ha et
  refine ⟨x,fun h => hx (zero_dvd_iff.mp (by simpa only [h] using map_dvd x hd)),fun y hy => t y ?_⟩
  exact congrArg (fun z : A →+* Closure => z.comp f.toRingHom) hy

end
end ConjectureE.EtaleFibre
