import ConjectureE.ComparisonTheory.UniformPerturb
import Mathlib.Algebra.Module.Submodule.Union

/-! # Avoiding the other points of a prescribed finite fibre -/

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

theorem avoid [Infinite k] (u : J → A) (s : Set (Ideal A)) (hs : s.Finite)
    (hu : ∀ M ∈ s, ∃ j, u j ∉ M) :
    ∃ t : J → k, ∀ M ∈ s, combo u t ∉ M := by
  classical
  haveI := hs.fintype
  let L := Fintype.linearCombination k u
  let P (M : s) := (M.val.restrictScalars k).comap L
  have hp (M : s) : P M ≠ ⊤ := by
    obtain ⟨j,hj⟩ := hu M M.property
    intro he
    have e : Pi.single j (1 : k) ∈ P M := he.symm ▸ Submodule.mem_top
    change L (Pi.single j 1) ∈ M.val at e
    apply hj
    simpa [L,Fintype.linearCombination_apply,Pi.single_apply,ite_smul] using e
  obtain ⟨t,ht⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hp
  refine ⟨t,fun M hM => ?_⟩
  have h : L t ∉ M := ht ⟨M,hM⟩
  simpa only [L,Fintype.linearCombination_apply,Algebra.smul_def] using h

theorem maximal (e : A →ₐ[k] k) : (RingHom.ker e).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective e (fun x => ⟨algebraMap k A x,e.commutes x⟩)

theorem uniform_separating [Algebra.FiniteType k A] [Infinite k]
    (e : A →ₐ[k] k) (hd : ringKrullDim A ≤ n) (v : Fin n → A) :
    ∃ (w : Fin n → A) (b : A), (∀ i, w i - v i ∈ RingHom.ker e ^ 2) ∧
      b ∈ RingHom.ker e ^ 2 ∧ (∀ c : Fin n → k, (evals (perturb w b c)).toRingHom.Finite) ∧
      ∀ M : Ideal A, M.IsPrime → M.comap (evals w) = (RingHom.ker e).comap (evals w) →
        b ∈ M → M = RingHom.ker e := by
  classical
  haveI := Algebra.FiniteType.isNoetherianRing k A
  let m := RingHom.ker e
  haveI : m.IsMaximal := maximal e
  letI := Ideal.Quotient.field m
  haveI := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  obtain ⟨s,hs,hm⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (m ^ 2 : Ideal A))
  haveI := hs.fintype
  let u : s → A := Subtype.val
  obtain ⟨w,hw,hf⟩ := fixed e hd v u
  have H : (evals w).toRingHom.Finite := by
    have he : perturb w (combo u (0 : s → k)) (0 : Fin n → k) = w := by
      funext i
      simp only [perturb,Pi.zero_apply,map_zero,zero_mul,sub_zero]
    rw [← he]
    exact hf 0 0
  obtain ⟨T,hT,hmax,hmem⟩ := finite_fibre (AlgHom.id k A) Function.surjective_id (evals w) H m
  have hu (M : Ideal A) (hM : M ∈ T \ {m}) : ∃ j, u j ∉ M := by
    haveI := hmax M hM.1
    by_contra! h
    have le : m ^ 2 ≤ M := hm ▸ Submodule.span_le.mpr (fun x hx => h ⟨x,hx⟩)
    exact hM.2 ((maximal e).eq_of_le (Ideal.IsMaximal.ne_top ‹M.IsMaximal›)
      (fun x hx => (Ideal.IsPrime.pow_mem_iff_mem inferInstance 2 (by decide)).mp
        (le (Ideal.pow_mem_pow hx 2)))).symm
  obtain ⟨t,ht⟩ := avoid (k := k) u _ hT.diff hu
  refine ⟨w,combo u t,hw,squared m u (fun j => hm ▸ Submodule.subset_span j.property) t,
    hf t,fun M hM he hb => ?_⟩
  by_contra ne
  exact ht M ⟨hmem M hM (fun x hx => (show x = 0 from hx).symm ▸ M.zero_mem) he,ne⟩ hb

end
end ConjectureE.ComparisonTheory.Projection
