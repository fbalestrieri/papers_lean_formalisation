import ConjectureE.Projection.SeparatingCoordinate
import Mathlib.RingTheory.QuasiFinite.Basic

/-! # Finite projections with a single rational point over a prescribed image -/

open Polynomial
namespace ConjectureE.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {D S : Type} [CommRing D] [CommRing S] [Algebra k S] [Algebra k D]

theorem closed_image (f : S →ₐ[k] A) (m : Ideal A) [m.IsMaximal]
    [Module.Finite k (A ⧸ m)] : (m.comap f).IsMaximal := by
  letI := Ideal.Quotient.field m
  let u := (Ideal.Quotient.mkₐ k m).comp f
  have H : u.toRingHom.Finite := by
    apply RingHom.Finite.of_comp_finite (f := algebraMap k S)
    have h := (RingHom.finite_algebraMap (A := k) (B := A ⧸ m)).mpr inferInstance
    rw [← u.comp_algebraMap] at h
    exact h
  letI := u.toRingHom.toAlgebra
  haveI : Module.Finite S (A ⧸ m) := H
  have he : m.comap f = Ideal.comap (algebraMap S (A ⧸ m)) ⊥ := by
    ext x
    exact (Ideal.Quotient.eq_zero_iff_mem (I := m) (a := f x)).symm
  rw [he]
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _

theorem finite_fibre (q : A →ₐ[k] D) (hq : Function.Surjective q)
    (f : S →ₐ[k] A) (hf : (q.comp f).toRingHom.Finite)
    (m : Ideal A) [m.IsMaximal] [Module.Finite k (A ⧸ m)] :
    ∃ s : Set (Ideal A), s.Finite ∧ (∀ M ∈ s, M.IsMaximal) ∧
      ∀ M : Ideal A, M.IsPrime → RingHom.ker q ≤ M → M.comap f = m.comap f → M ∈ s := by
  let p := m.comap f
  haveI : p.IsMaximal := closed_image f m
  letI := (q.comp f).toRingHom.toAlgebra
  haveI : Module.Finite S D := hf
  refine ⟨_,(Algebra.QuasiFinite.finite_primesOver (S := D) p).image (Ideal.comap q),
    ?_,?_⟩
  · rintro _ ⟨J,⟨hJ,hp⟩,rfl⟩
    haveI : J.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap J
      (show (J.under S).IsMaximal from hp.over ▸ ‹p.IsMaximal›)
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' q.toRingHom
      (RingHom.isIntegral_of_surjective _ hq) J
  · intro M hM hqM he
    have hc : (M.map q).comap q = M := by
      rw [Ideal.comap_map_of_surjective q hq]
      exact sup_eq_left.mpr hqM
    refine ⟨M.map q,⟨Ideal.map_isPrime_of_surjective hq hqM,⟨?_⟩⟩,hc⟩
    exact he.symm.trans (congrArg (Ideal.comap f) hc.symm)

variable {n : ℕ}

structure Distinguished (I m : Ideal A) (f : S →ₐ[k] A) : Prop where
  finite : ((Ideal.Quotient.mkₐ k I).comp f).toRingHom.Finite
  residue : Function.Surjective ((Ideal.Quotient.mkₐ k m).comp f)
  single : ∀ M : Ideal A, M.IsPrime → I ≤ M → M.comap f = m.comap f → M = m

theorem finite_distinguished [CharZero k] [Algebra.FiniteType k A]
    (I m : Ideal A) [m.IsMaximal] (hi : I ≤ m)
    (hd : ringKrullDim (A ⧸ I) ≤ n) (v : Fin (n+1) → A) :
    ∃ w : Fin (n+1) → A, (∀ i, Stationary k m (w i - v i)) ∧
      Distinguished I m (MvPolynomial.aeval (R := k) w) := by
  letI := Ideal.Quotient.field m
  haveI := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  haveI : Nontrivial (A ⧸ I) :=
    Function.Surjective.nontrivial (Ideal.Quotient.factor_surjective hi)
  let q := Ideal.Quotient.mkₐ k I
  let e := Ideal.Quotient.factorₐ k hi
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k I
  obtain ⟨f,hf,hfin⟩ := finite_jets q hq e hd (v ∘ Fin.succ)
  have hker : RingHom.ker (e.comp q) = m := Ideal.Quotient.mkₐ_ker k m
  rw [hker] at hf
  let u := MvPolynomial.aeval (R := k) f
  have hu : (q.comp u).toRingHom.Finite := by
    unfold u
    rw [MvPolynomial.comp_aeval]
    exact hfin
  obtain ⟨s,hs,hm,hsM⟩ := finite_fibre q hq u hu m
  obtain ⟨g,P,hg,hgen,hP,hsep⟩ := separating (k := k) m s hs hm (v 0)
  let w : Fin (n+1) → A := Fin.cons g f
  let φ := MvPolynomial.aeval (R := k) w
  have hX : φ (MvPolynomial.X 0) = g := by simp [φ,w]
  have hr : φ.comp (MvPolynomial.rename Fin.succ) = u := by
    ext i
    simp [φ,u,w]
  refine ⟨w,?_,⟨?_,?_,?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hg
    | succ i =>
      refine ⟨X,separable_X,?_⟩
      simpa [w] using hf i
  · rw [← hr] at hu
    rw [← AlgHom.comp_assoc] at hu
    exact RingHom.Finite.of_comp_finite (g := (q.comp φ).toRingHom)
      (f := (MvPolynomial.rename (R := k) (@Fin.succ n)).toRingHom) hu
  · intro a
    obtain ⟨p,hp⟩ := hgen a
    refine ⟨aeval (MvPolynomial.X 0) p,?_⟩
    rw [← aeval_algHom_apply,AlgHom.comp_apply,hX]
    exact hp
  · intro M hM hI he
    have hc : M.comap u = m.comap u := by
      rw [← hr]
      exact congrArg (Ideal.comap (MvPolynomial.rename Fin.succ)) he
    have hqI : RingHom.ker q = I := Ideal.Quotient.mkₐ_ker k I
    apply hsep M (hsM M hM (hqI.symm ▸ hI) hc)
    have hpg : φ (aeval (MvPolynomial.X 0) P) = aeval g P := by
      rw [← aeval_algHom_apply,hX]
    rw [← hpg] at hP ⊢
    change aeval (MvPolynomial.X 0) P ∈ M.comap φ
    rw [show M.comap φ = m.comap φ from he]
    exact hP

end
end ConjectureE.Projection
