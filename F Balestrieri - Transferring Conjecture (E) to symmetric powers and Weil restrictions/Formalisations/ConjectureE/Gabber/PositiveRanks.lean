import ConjectureE.Gabber.PowerNormalisation

/-! # Positive additive functionals and constant rank in the Grothendieck group -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι J : Type}

open scoped TensorProduct
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {d r m n : ℕ}

namespace KZero

variable {d r : ℕ} [Algebra k R] [Infinite k] [Nontrivial R]

theorem vanish_on_rank_zero (h : Generated k R d) (v : KZero R →+ ℤ)
    (hv : ∀ A : FinProj R, 0 ≤ v (cl A)) (x : KZero R)
    (hx : ∀ p : PrimeSpectrum R, rank p x = 0) : v x = 0 := by
  have he (t : ℤ) : 0 ≤ v (d : KZero R) + t * v x := by
    obtain ⟨A,e⟩ := realise h ((d : KZero R) + t • x)
      (by intro p; rw [map_add,map_natCast,map_zsmul,hx,smul_zero,add_zero])
    have hm := hv A
    rw [e,map_add,map_zsmul,smul_eq_mul] at hm
    exact hm
  let c := v (d : KZero R)
  have hc : 0 ≤ c := by simpa [c] using he 0
  rcases lt_trichotomy (v x) 0 with hx'|hx'|hx'
  · have hl : v x ≤ -1 := by omega
    have hu := he (c+1)
    change 0 ≤ c + (c+1) * v x at hu
    nlinarith
  · exact hx'
  · have hl : 1 ≤ v x := by omega
    have hu := he (-(c+1))
    change 0 ≤ c + -(c+1) * v x at hu
    nlinarith

theorem positive_rank (h : Generated k R d) (v : KZero R →+ ℤ)
    (hv : ∀ A : FinProj R, 0 ≤ v (cl A)) (A : FinProj R) (ha : A.HasRank r) :
    v (cl A) = r * v (cl (pack R R)) := by
  have he := vanish_on_rank_zero h v hv (cl A - r • cl (pack R R)) (by
    intro p
    rw [map_sub,map_nsmul,rank_cl,ha,show cl (pack R R) = 1 from rfl,map_one,
      nsmul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_nsmul,nsmul_eq_mul,sub_eq_zero] at he
  exact he

end KZero

end
end ConjectureE.Gabber
