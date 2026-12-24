import ConjectureE.Gabber.RankNilpotence
import ConjectureE.Gabber.IntegralPowerCorrection

/-! # Free tensor powers and normalisation of finite projective modules -/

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

namespace FinProj

/-- Uniform fibre rank. -/
def HasRank (A : FinProj R) (r : ℕ) := ∀ p : PrimeSpectrum R, rankAtStalk A p = r

theorem rank_eq_iff (A : FinProj R) (r : ℕ) :
    A.HasRank r ↔ ∀ p : PrimeSpectrum R, KZero.rank p (KZero.cl A) = r := by
  simp only [HasRank,KZero.rank_cl,Int.ofNat_inj]

theorem HasRank.power {A : FinProj R} (ha : A.HasRank r) (n : ℕ) : (A.power n).HasRank (r^n) := by
  rw [rank_eq_iff] at ha ⊢
  intro p
  rw [KZero.cl_power,map_pow,ha,Nat.cast_pow]

theorem HasRank.copies {A : FinProj R} (ha : A.HasRank r) (n : ℕ) : (A.copies n).HasRank (n*r) := by
  rw [rank_eq_iff] at ha ⊢
  intro p
  rw [KZero.cl_copies,nsmul_eq_mul,map_mul,map_natCast,ha,Nat.cast_mul]

open KZero

theorem HasRank.nil {A : FinProj R} (ha : A.HasRank r) : IsNilpotent (cl A - (r : KZero R)) :=
  KZero.nilpotent fun p => by rw [map_sub,map_natCast,(rank_eq_iff _ _).mp ha p,sub_self]

theorem HasRank.free_class [Nontrivial R] {A : FinProj R} (ha : A.HasRank r) [Free R A] :
    cl A = (r : KZero R) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have he := ha p
  rw [rankAtStalk_eq_finrank_of_free] at he
  rw [cl_free]
  exact congrArg Nat.cast (show finrank R A = r from he)

variable [Nontrivial R] [Algebra k R] [Infinite k] {A : FinProj R}

theorem free_copies (h : Generated k R d) (ha : A.HasRank r) (hr : 0 < r)
    (hn : 0 < n) (H : Free R (A.power n)) :
    ∃ c : ℕ, 0 < c ∧ Free R (A.copies c) := by
  have he := (ha.power n).free_class
  rw [cl_power,Nat.cast_pow] at he
  obtain ⟨c,hc,hx⟩ := power_torsion hr hn (cl A) ha.nil he
  refine ⟨(d+1)*c,Nat.mul_pos (Nat.succ_pos _) hc,?_⟩
  apply KZero.free h (n := (d+1)*(c*r))
  · rw [cl_copies,nsmul_eq_mul,Nat.cast_mul,mul_assoc,hx,Nat.cast_mul,Nat.cast_mul]
  · exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (Nat.mul_pos hc hr))

theorem normalise (h : Generated k R d) (ha : A.HasRank r) (hr : 0 < r)
    (hn : 0 < n) :
    ∃ (B : FinProj R) (t : ℕ), 0 < t ∧ B.HasRank t ∧ Free R (A.tensor (B.power n)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m,hm⟩ := ha.nil
  obtain ⟨y,t,s,ht,hs,hy,hy'⟩ := inverse_power (m := m) hr n (cl A) (by rw [pow_succ,hm,zero_mul])
  let a := d+1
  let z := (a : KZero R) * y
  have he (p : PrimeSpectrum R) : KZero.rank p z = (↑(a*t) : ℤ) := by
    rw [show z = (a : KZero R)*y from rfl,map_mul,map_natCast,
      hy' _ ((rank_eq_iff _ _).mp ha p),Nat.cast_mul]
  have hlt : d < a*t := lt_of_lt_of_le (Nat.lt_succ_self d) (Nat.le_mul_of_pos_right _ ht)
  obtain ⟨B,hB⟩ := realise h z (fun p => by rw [he]; omega)
  refine ⟨B,a*t,by omega,(rank_eq_iff _ _).mpr (fun p => by rw [hB,he]),?_⟩
  apply KZero.free h (n := (a^(n+1))*s)
  · rw [cl_tensor,cl_power,hB,show z = (a : KZero R)*y from rfl,mul_pow,
      mul_left_comm,hy,Nat.cast_mul,Nat.cast_pow]
  · have H : a ≤ a^(n+1) := by
      rw [pow_succ',show a = d+1 from rfl]
      exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (H.trans (Nat.le_mul_of_pos_right _ hs))

end FinProj

end
end ConjectureE.Gabber
