import ConjectureE.PowerFree.SpreadRadical

/-! # Local representatives of nonzero rational functions modulo powers -/

open UniqueFactorizationMonoid
namespace ConjectureE.PowerFree
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A B F : Type} [CommRing A] [CommRing B] [Field F] {m : ℕ}

theorem Bounded.mul_unit {a u : A} (h : Bounded m a) (hu : IsUnit u) :
    Bounded m (a*u) := by
  obtain ⟨d,hd,hr,c,e⟩ := h
  obtain ⟨v,rfl⟩ := hu
  exact ⟨d,hd,hr,(v⁻¹).val * c,by rw [e,mul_assoc,← mul_assoc v.val,Units.mul_inv,one_mul]⟩

theorem clear_fraction [IsDomain A] (P : Ideal A) [P.IsPrime]
    [UniqueFactorizationMonoid (Localization.AtPrime P)] (m : ℕ) {a b : A}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (x y r : A), x ≠ 0 ∧ y ≠ 0 ∧
      a * y ^ (m+1) = b * x ^ (m+1) * r ∧
      Bounded m (algebraMap A (Localization.AtPrime P) r) := by
  let L := Localization.AtPrime P
  let i := algebraMap A L
  have hi : Function.Injective i := IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  have h0 := mul_ne_zero ((map_ne_zero_iff i hi).mpr ha)
    (pow_ne_zero m ((map_ne_zero_iff i hi).mpr hb))
  obtain ⟨q,r,e,h⟩ := remove m h0
  obtain ⟨c,d,t,hc,hd⟩ := IsLocalization.surj₂ P.primeCompl L q r
  let s := t.val
  have ht : IsUnit (i s) := IsLocalization.map_units L t
  have hq : q ≠ 0 := by
    intro he
    rw [he,zero_pow (by omega : m+1 ≠ 0),zero_mul] at e
    exact h0 e
  have hs : s ≠ 0 := (map_ne_zero_iff i hi).mp ht.ne_zero
  have hc' : c ≠ 0 := (map_ne_zero_iff i hi).mp
    (hc ▸ mul_ne_zero hq ht.ne_zero)
  refine ⟨c,b*s^2,d*s^m,hc',mul_ne_zero hb (pow_ne_zero _ hs),?_,?_⟩
  · apply hi
    simp only [map_mul,map_pow]
    change q * i s = i c at hc
    change r * i s = i d at hd
    rw [← hc,← hd]
    calc
      _ = (i a * i b ^ m) * i b * (i s) ^ 2 * (i s ^ 2) ^ m := by ring
      _ = _ := by rw [e]; ring
  · change Bounded m (i _)
    change r * i s = i d at hd
    rw [map_mul,map_pow,← hd]
    exact (h.mul_unit ht).mul_unit (ht.pow m)

theorem local_representative [IsDomain A] [IsNoetherianRing A]
    (P : Ideal A) [P.IsPrime] [UniqueFactorizationMonoid (Localization.AtPrime P)]
    (m : ℕ) {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (x y r s : A), x ≠ 0 ∧ y ≠ 0 ∧ s ∉ P ∧
      a * y ^ (m+1) = b * x ^ (m+1) * r ∧
      ∀ (B : Type) [CommRing B] [Algebra A B] [IsLocalization.Away s B],
        Function.Injective (algebraMap A B) → Bounded m (algebraMap A B r) := by
  obtain ⟨x,y,r,hx,hy,e,h⟩ := clear_fraction P m ha hb
  obtain ⟨s,hs,H⟩ := spread P h
  exact ⟨x,y,r,s,hx,hy,hs,e,H⟩
end
end ConjectureE.PowerFree
