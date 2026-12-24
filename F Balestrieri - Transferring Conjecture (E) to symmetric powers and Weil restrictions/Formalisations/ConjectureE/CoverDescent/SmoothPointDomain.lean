import ConjectureE.SmoothDomain.TruncatedCoordinates
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule

/-! # A smooth integral affine variety with a rational point is geometrically integral -/

open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.CoverDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
variable {K E : Type} [Field K] [Field E]

/-- Scalar extension by a free module preserves separation for the
adic topology of a proper ideal of a Noetherian domain. -/
theorem separated_map [Algebra A B] [IsDomain A] [IsNoetherianRing A] [Module.Free A B]
    (I : Ideal A) (hi : I ≠ ⊤) (x : B)
    (hx : ∀ n : ℕ, x ∈ (I.map (algebraMap A B)) ^ n) : x = 0 := by
  let b := Module.Free.chooseBasis A B
  apply b.repr.injective
  rw [map_zero]
  ext i
  change b.coord i x = 0
  rw [← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isDomain I hi,Ideal.mem_iInf]
  intro n
  have H : x ∈ (I ^ n) • (⊤ : Submodule A B) := by
    rw [Ideal.smul_top_eq_map,Ideal.map_pow]
    exact hx n
  refine Submodule.smul_induction_on (p := fun y => b.coord i y ∈ I ^ n) H ?_ ?_
  · intro a ha y _
    rw [map_smul,smul_eq_mul]
    exact Ideal.mul_mem_right _ _ ha
  · intro y z hy hz; rw [map_add]; exact add_mem hy hz

theorem regular_outside [Algebra E B] (p : B →ₐ[E] E)
    (sep : ∀ x : B, (∀ n : ℕ, x ∈ RingHom.ker p ^ n) → x = 0)
    (b : B) (hb : p b ≠ 0) : b ∈ B⁰ := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  rw [mul_comm] at hx
  apply sep
  intro n
  induction n with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ n ih =>
    let c := algebraMap E B (p b)⁻¹
    have hc : 1 - c * b ∈ RingHom.ker p := by
      rw [RingHom.mem_ker,map_sub,map_one,map_mul,show c = algebraMap E B (p b)⁻¹ from rfl,
        AlgHom.commutes,show algebraMap E E = RingHom.id E from rfl,RingHom.id_apply,inv_mul_cancel₀ hb,sub_self]
    have H := Ideal.mul_mem_mul hc ih
    rw [sub_mul,one_mul,mul_assoc,hx,mul_zero,sub_zero] at H
    rwa [pow_succ']

/-- The only possible zero divisors are detected at the rational point.
Smoothness makes its local ring a domain. -/
theorem domain_of_separated [Algebra E B] [Algebra.Smooth E B]
    (p : B →ₐ[E] E)
    (sep : ∀ x : B, (∀ n : ℕ, x ∈ RingHom.ker p ^ n) → x = 0) : IsDomain B := by
  let m := RingHom.ker p
  haveI : m.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective p (fun y => ⟨algebraMap E B y,p.commutes y⟩)
  let L := Localization.AtPrime m
  haveI := Algebra.FiniteType.isNoetherianRing E B
  haveI : Algebra.FormallySmooth B L := Algebra.FormallySmooth.of_isLocalization m.primeCompl
  haveI := Algebra.FormallySmooth.comp E B L
  let F := IsLocalRing.ResidueField L
  let r := IsLocalRing.residue L
  have e (b : B) : r (algebraMap B L b) = algebraMap E F (p b) := by
    have H : b - algebraMap E B (p b) ∈ m := by
      rw [RingHom.mem_ker,map_sub,AlgHom.commutes,show algebraMap E E = RingHom.id E from rfl,RingHom.id_apply,sub_self]
    have h := (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff L m _).mpr H)
    rw [map_sub,map_sub,sub_eq_zero] at h
    rw [h,← IsScalarTower.algebraMap_apply E B L]
    rfl
  haveI : IsDomain L := by
    apply SmoothDomain.domain E
    intro x
    obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj m.primeCompl y
    have hb : p b ≠ 0 := b.property
    have eq := congrArg r h
    dsimp only at eq
    rw [map_mul,e,e] at eq
    refine ⟨p a / p b,?_⟩
    rw [map_div₀,div_eq_iff ((map_ne_zero_iff _ (algebraMap E F).injective).mpr hb)]
    exact eq.symm
  have le : m.primeCompl ≤ B⁰ := fun b hb => regular_outside p sep b hb
  exact Function.Injective.isDomain (algebraMap B L) (IsLocalization.injective L le)

/-- No perfection or algebraic-closedness assumption on the two fields
is required. Freeness over A transports the intersection calculation. -/
theorem tensor_integral [IsDomain A] [Algebra K A] [Algebra.Smooth K A]
    (o : A →ₐ[K] K) (E : Type) [Field E] [Algebra K E] : IsDomain (E ⊗[K] A) := by
  let R := E ⊗[K] A
  let ψ := Algebra.TensorProduct.map (AlgHom.id E E) o
  let e := Algebra.TensorProduct.rid K E E
  let p := e.toAlgHom.comp ψ
  letI : Algebra A R := Algebra.TensorProduct.rightAlgebra
  let u : (A ⊗[K] E) ≃ₐ[A] R :=
    { (Algebra.TensorProduct.comm K A E).toRingEquiv with
      commutes' := fun a => by
        change (Algebra.TensorProduct.comm K A E) (a ⊗ₜ[K] (1:E)) = _
        rw [Algebra.TensorProduct.comm_tmul]; rfl }
  haveI : Module.Free A R := Module.Free.of_equiv u.toLinearEquiv
  haveI := Algebra.FiniteType.isNoetherianRing K A
  have onto : Function.Surjective o := fun y => ⟨algebraMap K A y,o.commutes y⟩
  have ker : RingHom.ker p = (RingHom.ker o).map (algebraMap A R) := by
    change RingHom.ker (e.toRingEquiv.toRingHom.comp ψ.toRingHom) = _
    exact (RingHom.ker_comp_of_injective ψ.toRingHom (f := e.toRingEquiv.toRingHom)
      e.injective).trans (Algebra.TensorProduct.lTensor_ker o onto)
  apply domain_of_separated p
  rw [ker]
  exact separated_map _ (RingHom.ker_isMaximal_of_surjective o onto).ne_top

end
end ConjectureE.CoverDescent
