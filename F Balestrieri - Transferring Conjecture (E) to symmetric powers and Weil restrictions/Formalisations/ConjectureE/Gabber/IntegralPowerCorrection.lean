import Mathlib.Tactic.Ring

/-! # Integral power corrections in a commutative ring -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {R : Type*} [CommRing R]

/-- The first two terms of the binomial expansion with an exact remainder. -/
theorem power_linear (a b : R) (n : ℕ) :
    ∃ c : R, (a+b)^(n+1) = a^(n+1) + (n+1 : R)*a^n*b + b^2*c := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨(n+1 : R)*a^n+(a+b)*c,?_⟩
    rw [pow_succ (a+b) (n+1),hc,Nat.cast_succ]
    ring

theorem scalar_torsion {a b : R} (e : ∃ c : R, a*b = b^2*c) (h : IsNilpotent b) :
    ∃ m : ℕ, a^m*b = 0 := by
  obtain ⟨c,hc⟩ := e
  have he (m : ℕ) : a^m*b = b*(b*c)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_assoc,ih,← mul_assoc,hc,pow_succ (b*c)]
      ring
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by rw [he,mul_pow,hm,zero_mul,mul_zero]⟩

theorem power_torsion {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (x : R) (hx : IsNilpotent (x - (r : R))) (hp : x^n = (r : R)^n) :
    ∃ c : ℕ, 0 < c ∧ (c : R) * x = (c : R) * r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨u,hu⟩ := power_linear (r : R) (x-r) n
  rw [add_sub_cancel, hp] at hu
  let c := (n+1)*r^n
  have he : (c : R) * (x-r) = (x-r)^2 * (-u) := by
    have H := add_left_cancel (show (r : R)^(n+1) +
        ((n+1 : R)*r^n*(x-r)+(x-r)^2*u) = (r : R)^(n+1) + 0 from
          by rw [← add_assoc,← hu,add_zero])
    rw [mul_neg]
    simpa [c] using eq_neg_of_add_eq_zero_left H
  obtain ⟨m,hm⟩ := scalar_torsion ⟨-u,he⟩ hx
  refine ⟨c^m,pow_pos (Nat.mul_pos (Nat.succ_pos _) (pow_pos hr _)) _,?_⟩
  rw [Nat.cast_pow,← sub_eq_zero,← mul_sub]
  exact hm

theorem power_step (x a : R) (n : ℕ) :
    ∃ b : R, x * ((n+1 : R)*a - (x-a))^(n+1) - a * ((n+1 : R)*a)^(n+1) =
      (x-a)^2 * b := by
  obtain ⟨b,hb⟩ := power_linear ((n+1 : R)*a) (-(x-a)) n
  refine ⟨x*b - (n+1 : R)*((n+1 : R)*a)^n,?_⟩
  rw [sub_eq_add_neg ((n+1 : R)*a),hb]
  ring

/-- Eliminate a nilpotent error by repeatedly squaring it.
All correction factors have positive integral rank. -/
theorem inverse_power {m r : ℕ} (hr : 0 < r) (n : ℕ) (x : R)
    (hx : (x - (r : R))^(m+1) = 0) :
    ∃ (y : R) (t s : ℕ), 0 < t ∧ 0 < s ∧ x*y^(n+1) = s ∧
      ∀ φ : R →+* ℤ, φ x = r → φ y = t := by
  induction m generalizing r x with
  | zero =>
    rw [pow_one,sub_eq_zero] at hx
    exact ⟨1,1,r,Nat.one_pos,hr,by simp [hx],by simp⟩
  | succ m ih =>
    let a := (n+1)*r
    let y : R := a - (x-r)
    let s := r*a^(n+1)
    have ha : 0 < a := Nat.mul_pos (Nat.succ_pos _) hr
    have hs : 0 < s := Nat.mul_pos hr (pow_pos ha _)
    have he : (x*y^(n+1) - (s : R))^(m+1) = 0 := by
      obtain ⟨b,hb⟩ := power_step x (r : R) n
      simp only [s,y,a,Nat.cast_mul,Nat.cast_pow,Nat.cast_succ]
      rw [hb,mul_pow,← pow_mul,pow_eq_zero_of_le (by omega) hx,zero_mul]
    obtain ⟨z,t,u,ht,hu,hz,hφ⟩ := ih hs _ he
    refine ⟨y*z,a*t,u,Nat.mul_pos ha ht,hu,by rw [mul_pow,← mul_assoc,hz],?_⟩
    intro φ h
    have H : φ y = a := by simp [y,h]
    have G : φ (x*y^(n+1)) = s := by rw [map_mul,h,map_pow,H]; simp [s]
    rw [map_mul,H,hφ φ G,Nat.cast_mul a t]

end
end ConjectureE.Gabber
