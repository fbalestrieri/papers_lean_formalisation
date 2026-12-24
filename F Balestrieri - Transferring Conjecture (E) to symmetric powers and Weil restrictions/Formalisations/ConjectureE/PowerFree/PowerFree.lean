import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Removing powers from a rational function on a factorial local ring -/

open UniqueFactorizationMonoid
namespace ConjectureE.PowerFree
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A B F : Type} [CommRing A] [CommRing B] [Field F] {m : ℕ}

/-- The nonzero function divides the m-th power of a reduced equation. -/
def Bounded (m : ℕ) (r : A) := ∃ d : A, d ≠ 0 ∧ IsRadical d ∧ r ∣ d ^ m

theorem remove [IsDomain A] [UniqueFactorizationMonoid A] (m : ℕ) {x : A} (hx : x ≠ 0) :
    ∃ (q r : A), x = q ^ (m+1) * r ∧ Bounded m r := by
  obtain ⟨r,⟨q,e⟩,h⟩ := wellFounded_dvdNotUnit.has_min
    {r : A | ∃ q, x = q ^ (m+1) * r} ⟨x,1,by simp⟩
  subst x
  have hr := right_ne_zero_of_mul hx
  have hp (p : A) (hp : Prime p) : ¬ p ^ (m+1) ∣ r := by
    rintro ⟨t,ht⟩
    refine h t ⟨q*p,?_⟩ ⟨?_,p ^ (m+1),?_,ht.trans (mul_comm _ _)⟩
    · rw [mul_pow,mul_assoc,← ht]
    · exact right_ne_zero_of_mul (ht ▸ hr)
    · exact fun hz => hp.not_unit (isUnit_of_dvd_unit (dvd_pow_self p (Nat.succ_ne_zero m)) hz)

  classical
  letI : NormalizationMonoid A := UniqueFactorizationMonoid.normalizationMonoid
  refine ⟨q,r,rfl,radical r,radical_ne_zero,
    isRadical_iff_squarefree_or_zero.mpr (.inl squarefree_radical),?_⟩
  apply (dvd_iff_emultiplicity_le hr).mpr
  intro p hpr
  by_cases hd : p ∣ r
  · have hb := emultiplicity_lt_iff_not_dvd.mpr (hp p hpr)
    rw [Nat.cast_succ,ENat.lt_add_one_iff (by simp)] at hb
    exact hb.trans (pow_dvd_iff_le_emultiplicity.mp
      (pow_dvd_pow_of_dvd ((dvd_radical_iff_of_irreducible hpr.irreducible hr).mpr hd) m))
  · have hb := emultiplicity_lt_iff_not_dvd.mpr (show ¬ p ^ 1 ∣ r by simpa)
    rw [Nat.cast_one,ENat.lt_one_iff_eq_zero] at hb
    rw [hb]
    exact bot_le

variable [Algebra A F] [IsFractionRing A F]

theorem Bounded.regular [IsIntegrallyClosed A] {a b : A} (ha : Bounded m a)
    (w : F) (e : algebraMap A F a * w ^ (m+1) = algebraMap A F b) :
    ∃ x : A, algebraMap A F x = w := by
  obtain ⟨d,hd,hr,c,hc⟩ := ha
  have he : (algebraMap A F d * w) ^ (m+1) = algebraMap A F (d * (c*b)) := by
    rw [mul_pow,pow_succ,← map_pow,hc,map_mul,map_mul,map_mul,← e]
    ring
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (IsIntegral.of_pow (n := m+1) (by omega) (by rw [he]; exact isIntegral_algebraMap))
  have h : t ^ (m+1) = d * (c*b) := by
    apply IsFractionRing.injective A F
    rw [map_pow,ht,he]
  obtain ⟨x,hx⟩ := hr _ t ⟨_,h⟩
  refine ⟨x,?_⟩
  rw [hx,map_mul] at ht
  exact mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr hd) ht

/-- Two bounded equations differing by an n-th power up to units have
a regular and invertible ratio of roots. -/
theorem Bounded.unit [IsIntegrallyClosed A] {a b : A} (ha : Bounded m a)
    (hb : Bounded m b) (w : Fˣ) (u : Aˣ)
    (e : algebraMap A F a * w.val ^ (m+1) = algebraMap A F b * algebraMap A F u.val) :
    ∃ x : Aˣ, algebraMap A F x.val = w.val := by
  rw [← map_mul] at e
  obtain ⟨x,hx⟩ := ha.regular _ e
  have he : algebraMap A F b * (w⁻¹).val ^ (m+1) =
      algebraMap A F (a * (u⁻¹).val) := by
    rw [map_mul] at e
    rw [map_mul]
    apply mul_right_cancel₀ (w.isUnit.pow (m+1)).ne_zero
    rw [mul_assoc,← mul_pow,Units.inv_mul,one_pow,mul_one,mul_right_comm,e,
      mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]
  obtain ⟨y,hy⟩ := hb.regular _ he
  have ht : x*y = 1 := IsFractionRing.injective A F (by rw [map_mul,hx,hy,Units.mul_inv,map_one])
  exact ⟨⟨x,y,ht,(mul_comm ..).trans ht⟩,hx⟩
end
end ConjectureE.PowerFree
