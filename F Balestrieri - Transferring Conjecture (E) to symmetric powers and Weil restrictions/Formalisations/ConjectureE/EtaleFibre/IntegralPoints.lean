import ConjectureE.EtaleFibre.EtalePaths

/-! # Extending a geometric point to an integral algebra -/

open Polynomial
open scoped TensorProduct
namespace ConjectureE.EtaleFibre
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {A B Ω E : Type} [CommRing A] [CommRing B] [Field Ω] [Field E]

/-- Lying over, stated for a geometric point of the base. -/
theorem extend_integral [Algebra A B] [Algebra.IsIntegral A B] [Algebra A E] [IsAlgClosed E]
    (inj : Function.Injective (algebraMap A B)) : Nonempty (B →ₐ[A] E) := by
  let f := algebraMap A E
  haveI := RingHom.ker_isPrime f
  obtain ⟨Q,_,pr,hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f)
    (⊥ : Ideal B) (by
      intro a ha
      have e : algebraMap A B a = 0 := ha
      rw [inj (e.trans (map_zero _).symm)]
      exact zero_mem _)
  let p := Ideal.comap (algebraMap A B) Q
  let i : A ⧸ p →+* E :=
    Ideal.Quotient.lift p f (fun a ha => (RingHom.mem_ker.mp (hq ▸ ha)))
  have hi : Function.Injective i := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (show p = RingHom.ker f from hq).symm ▸ (show a ∈ RingHom.ker f from h)
  letI : Algebra (A ⧸ p) E := i.toAlgebra
  haveI : Module.IsTorsionFree (A ⧸ p) E := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  haveI : Module.IsTorsionFree (A ⧸ p) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Ideal.algebraMap_quotient_injective
  let g : B ⧸ Q →ₐ[A ⧸ p] E := IsAlgClosed.lift
  exact ⟨⟨g.toRingHom.comp (Ideal.Quotient.mk Q),fun a => g.commutes (Ideal.Quotient.mk p a)⟩⟩

/-- Over the generic point, an integral domain has no extra kernel
when it is embedded into an algebraically closed field over A. -/
theorem injective_integral [IsDomain A] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B]
    [Algebra A Ω] (inj : Function.Injective (algebraMap A Ω)) (g : B →ₐ[A] Ω) :
    Function.Injective g := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  by_contra hn
  obtain ⟨a,ha,y,hy⟩ := (Algebra.IsIntegral.isIntegral (R := A) x).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  apply ha
  apply inj
  rw [← g.commutes,hy,map_mul,hx,zero_mul,map_zero]

/-- Any specialization factors through the kernel of a point in the
generic fibre of a finite flat map, by going down. -/
theorem generic_below [IsDomain A] [Algebra A B] [Module.Finite A B] [Module.Flat A B]
    [Algebra A Ω] [IsAlgClosed Ω] (inj : Function.Injective (algebraMap A Ω))
    (y : B →+* E) : ∃ z : B →ₐ[A] Ω, ∀ b, z b = 0 → y b = 0 := by
  haveI := RingHom.ker_isPrime y
  let q := Ideal.under A (RingHom.ker y)
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  haveI : (RingHom.ker y).LiesOver q := ⟨rfl⟩
  obtain ⟨P,hP,hpr,hpo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := ⊥) (q := q) (RingHom.ker y)
    (show (⊥ : Ideal A) ≤ q from bot_le)
  haveI : Module.IsTorsionFree A (B ⧸ P) := by
    refine Module.isTorsionFree_iff_algebraMap_injective.mpr
      ((injective_iff_map_eq_zero _).mpr ?_)
    intro a ha
    rw [← Ideal.Quotient.mk_algebraMap,Ideal.Quotient.eq_zero_iff_mem] at ha
    rw [← Ideal.mem_bot, (Ideal.liesOver_iff P _).mp hpo]
    exact ha
  haveI : Module.IsTorsionFree A Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  let g : B ⧸ P →ₐ[A] Ω := IsAlgClosed.lift
  refine ⟨g.comp (Ideal.Quotient.mkₐ A P),fun b h => ?_⟩
  apply hP
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact injective_integral inj g (h.trans (map_zero _).symm)

end
end ConjectureE.EtaleFibre
