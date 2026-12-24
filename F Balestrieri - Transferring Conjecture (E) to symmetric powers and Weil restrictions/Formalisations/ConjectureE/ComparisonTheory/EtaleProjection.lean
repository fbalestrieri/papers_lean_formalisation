import ConjectureE.ComparisonTheory.PerturbValue

/-! # Finite projections that are étale over a full fibre -/

namespace ConjectureE.ComparisonTheory.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open ConjectureE.Projection
variable {k A D : Type} [Field k] [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    {n : ℕ}

local notation "Poly" i:arg => MvPolynomial (Fin i) k
local notation "evals" => MvPolynomial.aeval (R := k)

variable {ι J : Type} [Fintype ι] [Fintype J]

open IsLocalRing

theorem compare_preimage (w : Fin n → A) (b : A) (c : Fin n → k)
    (m : Ideal A) (hb : b ∈ m) : m.comap (evals (perturb w b c)) = m.comap (evals w) := by
  let f := Ideal.Quotient.mkₐ k m
  have he : f.comp (evals (perturb w b c)) = f.comp (evals w) := by
    ext i
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X,perturb,map_sub,map_mul,
      show f b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb,mul_zero,sub_zero]
  ext P
  rw [Ideal.mem_comap,Ideal.mem_comap,← Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.Quotient.eq_zero_iff_mem]
  exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun he P))

theorem fibre_values (e : A →ₐ[k] k) (v : Fin n → A) (m : Ideal A)
    (he : m.comap (evals v) = (RingHom.ker e).comap (evals v)) (i : Fin n) :
    v i - algebraMap k A (e (v i)) ∈ m := by
  have h : MvPolynomial.X i - MvPolynomial.C (e (v i)) ∈ (RingHom.ker e).comap (evals v) := by
    rw [Ideal.mem_comap,RingHom.mem_ker,map_sub,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
      map_sub,e.commutes]
    exact sub_self _
  rw [← he,Ideal.mem_comap,map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C] at h
  exact h

/-- The extra points over the image of the marked point lie in the
prescribed principal open. Every point in this fibre is unramified. -/
theorem projection [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k A] [IsDomain A]
    (e : A →ₐ[k] k) (v : Fin n → A) (hv : (evals v).toRingHom.Etale)
    (hd : ringKrullDim A = ↑n) {d : A} (hd' : d ≠ 0) :
    ∃ φ : Poly n →ₐ[k] A, φ.toRingHom.Finite ∧ φ.toRingHom.Flat ∧
      ∀ (m : Ideal A) [m.IsPrime], m.comap φ = (RingHom.ker e).comap φ →
        ((algebraMap A (Localization.AtPrime m)).comp φ.toRingHom).FormallyEtale ∧
        (m = RingHom.ker e ∨ d ∉ m) := by
  obtain ⟨w,b,hw,hb,hfin,hsep⟩ := uniform_separating e hd.le v
  obtain ⟨c,hc⟩ := perturb_value w (e ∘ w) hd b hd'
  let u := perturb w b c
  have H := hfin c
  refine ⟨evals u,H,GeometricCohomology.Parameters.finite_flat_etale _ (evals v) H hv,fun m hm h => ?_⟩
  have hb' : b ∈ RingHom.ker e := Ideal.pow_le_self (by decide : 2 ≠ 0) hb
  by_cases hbm : b ∈ m
  · have he := hsep m hm ((compare_preimage w b c m hbm).symm.trans
      (h.trans (compare_preimage w b c _ hb'))) hbm
    subst m
    refine ⟨etale_at_coordinates v u hv _ (fun i => ⟨X,separable_X,?_⟩),.inl rfl⟩
    rw [aeval_X,show u i = w i - _ from rfl,sub_right_comm]
    exact (RingHom.ker e ^ 2 : Ideal A).sub_mem (hw i) (Ideal.mul_mem_left _ _ hb)
  let L := Localization.AtPrime m
  let f := IsScalarTower.toAlgHom k A L
  have hf : f.toRingHom.FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_isLocalization m.primeCompl)
  have he (a : A) : f a ∈ maximalIdeal L ↔ a ∈ m := IsLocalization.AtPrime.to_map_mem_maximal_iff L m a
  have hu (i : Fin n) : f (u i) - algebraMap k L ((e ∘ w) i) ∈ maximalIdeal L := by
    have hr := (he _).mpr (fibre_values e u m h i)
    rw [map_sub,f.commutes,show e (u i) = e (w i) by
      rw [show u i = w i - _ from rfl,map_sub,map_mul,RingHom.mem_ker.mp hb',mul_zero,sub_zero]] at hr
    exact hr
  obtain ⟨hg,het⟩ := hc f hf (notMem_maximalIdeal.mp (mt (he b).mp hbm)) hu
  refine ⟨?_,.inr (mt (he d).mpr (notMem_maximalIdeal.mpr hg))⟩
  change (f.comp (evals u)).toRingHom.FormallyEtale
  rw [MvPolynomial.comp_aeval]
  exact het

end
end ConjectureE.ComparisonTheory.Projection
