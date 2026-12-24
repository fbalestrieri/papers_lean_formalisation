import ConjectureE.Projection.SeparatingCoordinate
import ConjectureE.GenericSmoothness.DifferentialSplitting

/-! # Perturbations of étale coordinates with the same cotangent vectors -/

open KaehlerDifferential IsLocalRing
open scoped KaehlerDifferential TensorProduct

open Polynomial
namespace ConjectureE.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {L : Type} [CommRing L] [IsLocalRing L] [Algebra k L] {ι : Type}

omit [IsLocalRing L] in
theorem Stationary.map {m : Ideal A} {z : A} (hz : Stationary k m z) (f : A →ₐ[k] L)
    {p : Ideal L} (h : m ≤ p.comap f) : Stationary k p (f z) := by
  obtain ⟨P,hP,hz⟩ := hz
  refine ⟨P,hP,?_⟩
  rw [aeval_algHom_apply]
  have hm := Ideal.mem_map_of_mem f hz
  rw [Ideal.map_pow] at hm
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr h) _ hm

theorem Stationary.differential {z : L} (hz : Stationary k (maximalIdeal L) z) :
    D k L z ∈ maximalIdeal L • (⊤ : Submodule L Ω[L⁄k]) := by
  obtain ⟨P,hP,hz⟩ := hz
  have hp : IsUnit (aeval z P.derivative) := by
    obtain ⟨a,b,e⟩ := (show IsCoprime P P.derivative from hP).map (aeval z).toRingHom
    apply notMem_maximalIdeal.mp
    intro h
    apply (maximalIdeal L).ne_top_iff_one.mp (maximalIdeal.isMaximal L).ne_top
    rw [← e]
    exact (maximalIdeal L).add_mem ((maximalIdeal L).mul_mem_left a
      (Ideal.pow_le_self (by decide : 2 ≠ 0) hz)) ((maximalIdeal L).mul_mem_left b h)
  apply (Submodule.smul_mem_iff_of_isUnit _ hp).mp
  rw [← Derivation.map_aeval]
  rw [sq] at hz
  refine Submodule.mul_induction_on (C := fun x => D k L x ∈ maximalIdeal L •
    (⊤ : Submodule L Ω[L⁄k])) hz ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem_smul ha Submodule.mem_top)
      (Submodule.smul_mem_smul hb Submodule.mem_top)
  · intro a b ih jh
    rw [map_add]
    exact Submodule.add_mem _ ih jh

omit [Algebra k L] in
theorem bijective_near_basis {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module L M] [Module L N] [Finite ι] (b : Module.Basis ι L M) (c : Module.Basis ι L N)
    (f : M →ₗ[L] N) (hf : ∀ i, f (b i) - c i ∈ maximalIdeal L • (⊤ : Submodule L N)) :
    Function.Bijective f := by
  haveI := Module.Finite.of_basis c
  let e := b.equiv c (Equiv.refl ι)
  apply OrzechProperty.bijective_of_surjective_of_injective e.toLinearMap f e.injective
  apply LinearMap.range_eq_top.mp
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _)
  apply le_trans c.span_eq.ge
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨b i,rfl⟩,_,Submodule.neg_mem _ (hf i),by abel⟩

theorem etale_of_bijective (k B L : Type) [Field k] [CommRing B] [CommRing L]
    [Algebra k B] [Algebra k L] [Algebra B L] [IsScalarTower k B L]
    [Algebra.FormallySmooth k L] (h : Function.Bijective (mapBaseChange k B L)) :
    Algebra.FormallyEtale B L := by
  let e := LinearEquiv.ofBijective _ h
  haveI : Algebra.FormallySmooth B L := GenericSmoothness.smooth_of_split k B L
    ⟨e.symm.toLinearMap,LinearMap.ext e.symm_apply_apply⟩
  refine ⟨?_,inferInstance⟩
  have hz : ∀ a : Ω[L⁄B], a = 0 := by
    intro a
    obtain ⟨x,rfl⟩ := map_surjective k B L a
    obtain ⟨y,rfl⟩ := h.2 x
    exact (exact_mapBaseChange_map k B L).apply_apply_eq_zero y
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

omit [IsLocalRing L] in
theorem coordinate_basis (v : ι → L)
    (h : (MvPolynomial.aeval (R := k) v).toRingHom.FormallyEtale) :
    ∃ b : Module.Basis ι L Ω[L⁄k], ∀ i, b i = D k L (v i) := by
  let f := MvPolynomial.aeval (R := k) v
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial ι k) L := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  haveI : Algebra.FormallyEtale (MvPolynomial ι k) L := h
  let b := (mvPolynomialBasis k ι).baseChange L
  let e := tensorKaehlerEquivOfFormallyEtale k (MvPolynomial ι k) L
  refine ⟨b.map e,fun i => ?_⟩
  rw [Module.Basis.map_apply,Module.Basis.baseChange_apply,mvPolynomialBasis_apply,
    tensorKaehlerEquivOfFormallyEtale_apply,mapBaseChange_tmul,one_smul,map_D]
  exact congrArg (D k L) (MvPolynomial.aeval_X _ _)

theorem stationary_coordinates [Finite ι] [Algebra.FormallySmooth k L]
    (v w : ι → L) (hv : (MvPolynomial.aeval (R := k) v).toRingHom.FormallyEtale)
    (hs : ∀ i, Stationary k (maximalIdeal L) (w i - v i)) :
    (MvPolynomial.aeval (R := k) w).toRingHom.FormallyEtale := by
  obtain ⟨b,hb⟩ := coordinate_basis v hv
  let f := MvPolynomial.aeval (R := k) w
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial ι k) L :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  apply etale_of_bijective k (MvPolynomial ι k) L
  apply bijective_near_basis ((mvPolynomialBasis k ι).baseChange L) b
  intro i
  rw [Module.Basis.baseChange_apply,mvPolynomialBasis_apply,mapBaseChange_tmul,
    one_smul,map_D,hb]
  have hx : algebraMap (MvPolynomial ι k) L (MvPolynomial.X i) = w i :=
    MvPolynomial.aeval_X _ _
  rw [hx,← map_sub]
  exact (hs i).differential

end
end ConjectureE.Projection
