import ConjectureE.GeometricCohomology.Restriction.LowDegree
import Mathlib.RingTheory.SimpleModule.Basic

/-! # Detecting integral first homology by prime cyclic coefficients -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

/-- Every nonzero finitely generated abelian group has a quotient of
prime order. Choose a maximal submodule, identify its quotient with a
quotient of the integers and reduce modulo a prime. -/
theorem prime_quotient (M : Type) [AddCommGroup M] [Module ℤ M] [Module.Finite ℤ M]
    [Nontrivial M] :
    ∃ (p : ℕ) (_ : p.Prime) (q : M →ₗ[ℤ] ZMod p), Function.Surjective q := by
  obtain ⟨N,hN,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule ℤ M)).resolve_left bot_ne_top
  obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hN)
  let a := Submodule.IsPrincipal.generator I
  have ha : Ideal.span {a} = I := Submodule.IsPrincipal.span_singleton_generator I
  have h : a.natAbs ≠ 1 := fun h =>
    hI.ne_top (ha.symm.trans (Ideal.span_singleton_eq_top.mpr (Int.isUnit_iff_natAbs_eq.mpr h)))
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  let l := (Int.castRingHom (ZMod p)).toIntAlgHom.toLinearMap
  have hl : I ≤ LinearMap.ker l := by
    intro x hx
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr
    exact dvd_trans (Int.natCast_dvd.mpr hd) (Ideal.mem_span_singleton.mp (ha.symm ▸ hx))
  let q := I.liftQ l hl
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨I.mkQ z,rfl⟩
  exact ⟨p,hp,q.comp (e.toLinearMap.comp N.mkQ),hq.comp (e.surjective.comp N.mkQ_surjective)⟩

/-- For a finite-type integral homology group, vanishing of cohomology in
all prime characteristics detects vanishing of the group itself. -/
theorem homology_zero_of_prime [Module.Projective ℤ (C.X (n-1))]
    [Module.Finite ℤ (homology C n)]
    (h : ∀ p : ℕ, p.Prime → Subsingleton (H C (ZMod p) n)) :
    Subsingleton (homology C n) := by
  rcases subsingleton_or_nontrivial (homology C n) with hs | hn
  · exact hs
  obtain ⟨p,hp,q,hq⟩ := prime_quotient (homology C n)
  haveI := h p hp
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,rfl⟩ := universal_surjective q
  obtain ⟨z,hz⟩ := hq 1
  apply False.elim
  apply zero_ne_one (α := ZMod p)
  rw [Subsingleton.elim x 0,map_zero,LinearMap.zero_apply] at hz
  exact hz

theorem integral_zero_of_prime [Module.Finite ℤ (integral X n)]
    (h : ∀ p : ℕ, p.Prime → Subsingleton (Singular X (ZMod p) n)) :
    Subsingleton (integral X n) := by
  haveI := singular_projective X (n-1)
  exact homology_zero_of_prime h

end
end ConjectureE.GeometricCohomology.Lefschetz
