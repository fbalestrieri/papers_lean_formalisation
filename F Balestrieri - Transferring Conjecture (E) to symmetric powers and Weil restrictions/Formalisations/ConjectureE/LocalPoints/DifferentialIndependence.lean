import ConjectureE.LocalPoints.FrobeniusTest

/-! # Independence of functions over high Frobenius powers -/

namespace ConjectureE.LocalPoints
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] {p : ℕ}

open Filter

variable {ι : Type} {s : Finset ι} {u : ι → R} {D : Derivation ℤ R R}

/-- The constant field of the fractions is the rational field. -/
def RationalConstants (D : Derivation ℤ R R) : Prop :=
  ∀ a b : R, b ≠ 0 → b * D a = a * D b →
    ∃ c d : ℤ, d ≠ 0 ∧ (d : R) * a = (c : R) * b

def Independent (s : Finset ι) (u : ι → R) : Prop :=
  ∀ c : ι → ℤ, ∑ i ∈ s, (c i : R) * u i = 0 → ∀ i ∈ s, c i = 0

theorem Independent.ne (h : Independent s u) {i : ι} (hi : i ∈ s) : u i ≠ 0 := by
  classical
  intro he
  have H := h (fun j => if i = j then 1 else 0) (by simp [hi,he]) i hi
  simp at H

def bracket (D : Derivation ℤ R R) (a b : R) := a * D b - b * D a

theorem bracket_linear (D : Derivation ℤ R R) (a : R) (c : ι → ℤ) (s : Finset ι) (u : ι → R) :
    bracket D a (∑ i ∈ s, (c i : R) * u i) =
      ∑ i ∈ s, (c i : R) * bracket D a (u i) := by
  simp only [bracket,map_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,
    D.leibniz,smul_eq_mul,D.map_intCast,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Independent.brackets [DecidableEq ι] (hc : RationalConstants D)
    {j : ι} (hj : j ∉ s) (h : Independent (insert j s) u) :
    Independent s (fun i => bracket D (u j) (u i)) := by
  intro c he i hi
  rw [← bracket_linear,bracket,sub_eq_zero] at he
  obtain ⟨a,b,hb,e⟩ := hc _ _ (h.ne (Finset.mem_insert_self _ _)) he
  let c' : ι → ℤ := fun t => if t = j then -a else b * c t
  have ez : ∑ t ∈ insert j s, (c' t : R) * u t = 0 := by
    rw [Finset.sum_insert hj]
    have hs : ∑ t ∈ s, (c' t : R) * u t = (b:R) * ∑ t ∈ s, (c t:R) * u t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      simp only [c',if_neg (show t ≠ j from fun hh => hj (hh ▸ ht)),Int.cast_mul,mul_assoc]
    rw [hs,e]
    simp [c']
  have hi' := h c' ez i (Finset.mem_insert_of_mem hi)
  rw [show c' i = b * c i from if_neg (show i ≠ j from fun hh => hj (hh ▸ hi))] at hi'
  exact (mul_eq_zero.mp hi').resolve_left hb

theorem iter_mod (D : Derivation ℤ R R) {v : R} (h : (p:R) ∣ v) (n : ℕ) :
    (p:R) ∣ D^[n] v := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,iter_constant D _ _ _ (D.map_natCast _)⟩

theorem bracket_mod (D : Derivation ℤ R R) (a : R) (s : Finset ι) (u v : ι → R)
    (h : (p:R) ∣ ∑ i ∈ s, u i * v i ^ p) :
    (p:R) ∣ ∑ i ∈ s, bracket D a (u i) * v i ^ p := by
  let z := ∑ i ∈ s, u i * v i ^ p
  have dz : (p:R) ∣ bracket D a z :=
    dvd_sub (dvd_mul_of_dvd_right (iter_mod D h 1) a) (dvd_mul_of_dvd_left h _)
  have he : bracket D a z = (∑ i ∈ s, bracket D a (u i) * v i ^ p) +
      (p:R) * ∑ i ∈ s, a * u i * v i^(p-1) * D (v i) := by
    simp only [z,bracket,map_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [D.leibniz,D.leibniz_pow]
    simp only [smul_eq_mul,nsmul_eq_mul]
    ring
  rw [he] at dz
  exact (dvd_add_left (dvd_mul_right _ _)).mp dz

/-- Nonzero functions and Frobenius powers of nonzero functions have
nonzero product modulo all sufficiently large primes. -/
def Survives (R : Type) [CommRing R] : Prop :=
  ∀ a b : R, a ≠ 0 → b ≠ 0 → ∀ᶠ p : ℕ in atTop, p.Prime → ¬ (p:R) ∣ a * b^p

/-- Eliminate terms by applying a first order differential operator
annihilating the pivot. This avoids a determinant or a separability
assumption after reduction. -/
theorem frobenius_independence (hc : RationalConstants D) (hs : Survives R)
    (hu : Independent s u) (v : ι → R) {j : ι} (hj : j ∈ s) (hv : v j ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ¬ (p:R) ∣ ∑ i ∈ s, u i * v i ^ p := by
  classical
  have H (t : Finset ι) (ht : j ∉ t) (w : ι → R) (hw : Independent (insert j t) w) :
      ∀ᶠ p : ℕ in atTop, p.Prime → ¬ (p:R) ∣ ∑ i ∈ insert j t, w i * v i ^ p := by
    induction t using Finset.induction_on generalizing w with
    | empty => simpa using hs (w j) (v j) (hw.ne (by simp)) hv
    | @insert a t ha ih =>
      rw [Finset.mem_insert,not_or] at ht
      rw [Finset.insert_comm] at hw ⊢
      have ha' : a ∉ insert j t := by simp [Ne.symm ht.1,ha]
      have h := ih ht.2 _ (Independent.brackets hc ha' hw)
      filter_upwards [h] with p hp hprime hd
      apply hp hprime
      have he := bracket_mod D (w a) _ _ _ hd
      rwa [Finset.sum_insert ha',show bracket D (w a) (w a) = 0 from sub_self _,
        zero_mul,zero_add] at he
  simpa only [Finset.insert_erase hj] using
    H (s.erase j) (Finset.notMem_erase _ _) u (by rwa [Finset.insert_erase hj])

end
end ConjectureE.LocalPoints
