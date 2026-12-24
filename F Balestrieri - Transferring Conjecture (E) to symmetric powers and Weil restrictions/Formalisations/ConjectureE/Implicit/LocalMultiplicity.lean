import ConjectureE.Implicit.DivisionInfinity

/-! # Local multiplicities on the moving divisor -/

namespace ConjectureE.Implicit.Deformation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {A : Type} [CommRing A] [IsLocalRing A]

/-- The two pairs of differences from the marked points are (L,M)
and (L',M'). The condition on W expresses invertibility of the linear
change from (L',M') to (B,D) near its common zeros. -/
structure LocalData (A : Type) [CommRing A] [IsLocalRing A] (n : ℕ) where
  L : A
  M : A
  L' : A
  M' : A
  B : A
  D : A
  H : A
  Q : A
  U : A
  W : A
  first : M*B = L*D
  second : W*L' ∈ Ideal.span {B,D} ∧ W*M' ∈ Ideal.span {B,D}
  move : H*U = B*Q^n
  regular : ¬IsUnit (H*L*L') → IsUnit (U*W)
  start : ¬IsUnit L → ¬IsUnit M → IsUnit B
  finish : ¬IsUnit L' → ¬IsUnit M' → IsUnit L ∧ L' ∣ B

namespace LocalData

variable {n : ℕ} (d : LocalData A n)

def atStart := ¬IsUnit d.L ∧ ¬IsUnit d.M
def atEnd := ¬IsUnit d.L' ∧ ¬IsUnit d.M'

theorem disjoint (h : d.atStart) : ¬d.atEnd :=
  fun e => h.1 (d.finish e.1 e.2).1

theorem both (hw : IsUnit d.W) (hb : ¬IsUnit d.B) (hd : ¬IsUnit d.D) : d.atEnd := by
  have h : Ideal.span {d.B,d.D} ≤ IsLocalRing.maximalIdeal A :=
    Ideal.span_le.mpr (Set.pair_subset_iff.mpr ⟨hb,hd⟩)
  exact ⟨fun he => (show ¬IsUnit (d.W*d.L') from h d.second.1) (hw.mul he),
    fun he => (show ¬IsUnit (d.W*d.M') from h d.second.2) (hw.mul he)⟩

theorem atEnd_of_div (hw : IsUnit d.W) (hl : IsUnit d.L) (hb : ¬IsUnit d.B) : d.atEnd := by
  apply d.both hw hb
  intro hd
  have H := hl.mul hd
  rw [← d.first] at H
  exact hb (isUnit_of_mul_isUnit_right H)

theorem atEnd_dvd (hw : IsUnit d.W) (he : d.atEnd) : d.B ∣ d.L' := by
  have hl := (d.finish he.1 he.2).1
  have hd : d.B ∣ d.D := by
    obtain ⟨z,hz⟩ := hl.dvd (a := 1)
    exact ⟨d.M*z,by rw [mul_left_comm,← mul_assoc,d.first,mul_right_comm,← hz,one_mul]⟩
  have eq : d.B ∣ d.W*d.L' := by
    obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp d.second.1
    rw [← e]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hd _)
  obtain ⟨z,hz⟩ := hw.dvd (a := 1)
  have := dvd_mul_of_dvd_left eq z
  rwa [mul_right_comm,← hz,one_mul] at this

theorem off_marks (hw : IsUnit d.W) (hs : ¬d.atStart) (he : ¬d.atEnd) (v : A → ℤ)
    (mul : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (unit : ∀ a, IsUnit a → v a = 0) (hl : d.L ≠ 0) (hb : d.B ≠ 0) :
    v d.B = v d.L := by
  by_cases hu : IsUnit d.L
  · have H : IsUnit d.B := by_contra fun h => he (d.atEnd_of_div hw hu h)
    rw [unit _ H,unit _ hu]
  have hm : IsUnit d.M := by_contra fun h => hs ⟨hu,h⟩
  have hd : IsUnit d.D := by
    by_contra hn
    apply he
    apply d.both hw _ hn
    intro h
    have H := hm.mul h
    rw [d.first] at H
    exact hu (isUnit_of_mul_isUnit_left H)
  have e := congrArg v d.first
  rwa [mul _ _ hm.ne_zero hb,mul _ _ hl hd.ne_zero,unit _ hm,unit _ hd,zero_add,add_zero] at e

variable [IsDomain A]

theorem end_order (hw : IsUnit d.W) (he : d.atEnd)
    (v : A → ℤ) (mul : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (unit : ∀ a, IsUnit a → v a = 0) (hb : d.B ≠ 0) : v d.B = v d.L' := by
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd (d.atEnd_dvd hw he) (d.finish he.1 he.2).2
  rw [← hu,mul _ _ hb u.ne_zero,unit _ u.isUnit,add_zero]

open scoped Classical in
theorem order_formula (v : A → ℤ) (mul : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (unit : ∀ a, IsUnit a → v a = 0)
    (hh : d.H ≠ 0) (hl : d.L ≠ 0) (hn : 0 < n) :
    (n : ℤ) ∣ v d.H - v d.L + (if d.atStart then v d.L else 0) -
      (if d.atEnd then v d.L' else 0) := by
  classical
  by_cases h : IsUnit (d.H*d.L*d.L')
  · rw [IsUnit.mul_iff,IsUnit.mul_iff] at h
    rw [unit _ h.1.1,unit _ h.1.2,unit _ h.2]
    simp
  obtain ⟨hu,hw⟩ := IsUnit.mul_iff.mp (d.regular h)
  have e := d.move
  have ne := mul_ne_zero hh hu.ne_zero
  rw [e] at ne
  obtain ⟨hb,hq⟩ := mul_ne_zero_iff.mp ne
  have hq' : d.Q ≠ 0 := mt (fun h : d.Q = 0 => show d.Q^n = 0 by rw [h,zero_pow hn.ne']) hq
  have pow (r : ℕ) : v (d.Q^r) = r * v d.Q := by
    induction r with
    | zero => rw [pow_zero,unit _ isUnit_one,Nat.cast_zero,zero_mul]
    | succ r ih =>
      rw [pow_succ,mul _ _ (pow_ne_zero _ hq') hq',ih,Nat.cast_succ,add_mul,one_mul]
  have he := congrArg v e
  rw [mul _ _ hh hu.ne_zero,unit _ hu,add_zero,mul _ _ hb hq,pow] at he
  refine ⟨v d.Q,?_⟩
  by_cases hs : d.atStart
  · rw [if_pos hs,if_neg (d.disjoint hs),he,unit _ (d.start hs.1 hs.2)]
    ring
  rw [if_neg hs,he]
  by_cases hy : d.atEnd
  · rw [if_pos hy,d.end_order hw hy v mul unit hb,unit _ (d.finish hy.1 hy.2).1]
    ring
  rw [if_neg hy,d.off_marks hw hs hy v mul unit hl hb]
  ring

end LocalData

end
end ConjectureE.Implicit.Deformation
