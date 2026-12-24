import ConjectureE.SheafLift.GenericSplitting

/-! # Splitting all the exceptional fibres over one finite Galois extension -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal NormalOpen Polynomial
open scoped TensorProduct nonZeroDivisors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

attribute [local instance] Polynomial.algebra

variable {k Ω K : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [Field K] [Algebra k K] {B : Type} [CommRing B] [Algebra k[X] B]

theorem root_point [Algebra.Etale k[X] B] [Module.FaithfullyFlat k[X] B]
    [Algebra k B] [IsScalarTower k k[X] B] (α : Ω) :
    ∃ z : B →ₐ[k] Ω, ∀ p : k[X], z (algebraMap k[X] B p) = aeval α p := by
  letI : Algebra k[X] Ω := (aeval α : k[X] →ₐ[k] Ω).toRingHom.toAlgebra
  obtain ⟨z⟩ := algebraic_point (R := k[X]) (B := B) (Ω := Ω)
  refine ⟨⟨z.toRingHom,fun t => ?_⟩,fun p => z.commutes p⟩
  rw [IsScalarTower.algebraMap_apply k k[X] B]
  exact (z.commutes _).trans ((aeval α : k[X] →ₐ[k] Ω).commutes t)

theorem support_roots [IsGalois k Ω] [FiniteDimensional k K] [Algebra.Etale k[X] B]
    [Module.FaithfullyFlat k[X] B] (j : K →ₐ[k] Ω) (s : k[X]) :
    ∃ (M : FiniteGaloisIntermediateField k Ω) (_ : K →ₐ[k] M),
      ∀ α ∈ s.rootSet Ω, ∃ z : B →+* M, ∀ p : k[X],
        algebraMap M Ω (z (algebraMap k[X] B p)) = aeval α p := by
  letI : Algebra k B := Algebra.compHom B (algebraMap k k[X])
  haveI : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans (R := k) (S := k[X]) inferInstance inferInstance
  choose z hz using fun α : s.rootSet Ω => root_point (k := k) (B := B) α.val
  choose t ht sub using fun α => subalgebra_generators (z α)
  let u := ⋃ α, t α
  haveI : IsGalois k (⊥ : IntermediateField k Ω) :=
    IsGalois.of_algEquiv (IntermediateField.botEquiv k Ω).symm
  obtain ⟨M,_,hj,hu⟩ := Tsen.support j u (Set.finite_iUnion ht) (⊥ : IntermediateField k Ω)
  let N := M.toIntermediateField.toSubalgebra
  refine ⟨M,j.codRestrict N hj,fun α hα => ?_⟩
  let a : s.rootSet Ω := ⟨α,hα⟩
  have hs : t a ⊆ N := (Set.subset_iUnion t a).trans hu
  exact ⟨((z a).codRestrict N (sub a N hs)).toRingHom,hz a⟩

variable [Algebra K Ω] [IsScalarTower k K Ω]

theorem root_kernel {s : k[X]} (hs : s ≠ 0) (p : PrimeSpectrum K[X])
    (hp : algebraMap k[X] K[X] s ∈ p.asIdeal) :
    ∃ α ∈ s.rootSet Ω, RingHom.ker (aeval α : K[X] →ₐ[K] Ω).toRingHom = p.asIdeal := by
  have hn : p.asIdeal ≠ ⊥ := by
    intro he
    rw [he,Ideal.mem_bot] at hp
    exact Polynomial.map_ne_zero (f := algebraMap k K) hs hp
  haveI : p.asIdeal.IsMaximal := p.isPrime.isMaximal hn
  letI : Field (K[X] ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  haveI := finite_of_finite_type_of_isJacobsonRing K (K[X] ⧸ p.asIdeal)
  let i : (K[X] ⧸ p.asIdeal) →ₐ[K] Ω := IsAlgClosed.lift (R := K)
  let e := i.comp (Ideal.Quotient.mkₐ K p.asIdeal)
  have he : aeval (e X) = e := Polynomial.algHom_ext (aeval_X _)
  have hk : RingHom.ker e.toRingHom = p.asIdeal := by
    ext x
    change i (Ideal.Quotient.mk _ x) = 0 ↔ _
    rw [map_eq_zero_iff i (show Function.Injective i from i.injective),Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨e X,mem_rootSet.mpr ⟨hs,?_⟩,by rw [he,hk]⟩
  rw [← aeval_map_algebraMap K,he]
  exact (show algebraMap k[X] K[X] s ∈ RingHom.ker e.toRingHom from hk.symm ▸ hp)

theorem rational_points {s : k[X]} (hs : s ≠ 0)
    (h : ∀ α ∈ s.rootSet Ω, ∃ z : B →+* K, ∀ r : k[X],
      algebraMap K Ω (z (algebraMap k[X] B r)) = aeval α r)
    (p : PrimeSpectrum K[X]) (hp : algebraMap k[X] K[X] s ∈ p.asIdeal) :
    ∃ (ε : K[X] →+* K) (z : B →+* K), Function.Surjective ε ∧ RingHom.ker ε = p.asIdeal ∧
        z.comp (algebraMap k[X] B) = ε.comp (algebraMap k[X] K[X]) := by
  obtain ⟨α,hα,hker⟩ := root_kernel (Ω := Ω) hs p hp
  obtain ⟨z,hz⟩ := h α hα
  let t := z (algebraMap k[X] B X)
  have ht : algebraMap K Ω t = α := (hz X).trans (aeval_X _)
  have he (r : K[X]) : algebraMap K Ω (eval t r) = aeval α r := by
    rw [aeval_def,← ht,eval₂_at_apply]
  refine ⟨evalRingHom t,z,fun x => ⟨C x,eval_C⟩,?_,?_⟩
  · rw [← hker]
    ext x
    change eval t x = 0 ↔ aeval α x = 0
    rw [← he,map_eq_zero_iff _ (algebraMap K Ω).injective]
  · apply RingHom.ext
    intro r
    apply (algebraMap K Ω).injective
    change algebraMap K Ω (z (algebraMap k[X] B r)) =
      algebraMap K Ω (eval t (r.map (algebraMap k K)))
    rw [hz,he,aeval_map_algebraMap]

end
end ConjectureE.SheafLift
