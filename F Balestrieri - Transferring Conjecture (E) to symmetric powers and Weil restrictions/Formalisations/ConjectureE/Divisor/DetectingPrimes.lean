import ConjectureE.Divisor.SectionPrimes
import ConjectureE.SheafLift.ReducedRepresentatives

/-! # Detecting bounded equations on a section -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder
open scoped nonZeroDivisors
namespace ConjectureE.Divisor
open CurveMap Infinitesimal SheafLift UniqueFactorizationMonoid
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}}

variable {A B F : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [UniqueFactorizationMonoid A] [Field F] [Algebra B F] [IsFractionRing B F]
    {m : ℕ}

omit [UniqueFactorizationMonoid A] in
theorem prime_bound {a p : A} (ha : PowerFree.Bounded m a) (hp : Prime p) :
    ¬ p ^ (m+1) ∣ a := by
  obtain ⟨d,hd,hr,e⟩ := ha
  intro h
  have he := h.trans e
  obtain ⟨b,hb⟩ := hp.dvd_of_dvd_pow ((dvd_pow_self p (Nat.succ_ne_zero m)).trans he)
  rw [hb,mul_pow,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at he
  exact hp.not_unit (hr.squarefree hd p (show p*p ∣ d by rw [hb]; exact mul_dvd_mul_left _ (hp.dvd_of_dvd_pow he)))

theorem power_lift (g : A →+* B) {p : A} (hp : Prime (g p)) (n : ℕ) {a : A}
    (ha : a ≠ 0) (h : ∀ q : A, Prime q → q ∣ a → p ∣ q)
    (e : g p ^ n ∣ g a) : p ^ n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hu : ¬ IsUnit a := fun hu => hp.not_unit
      (isUnit_of_dvd_unit ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans e) (hu.map g))
    obtain ⟨q,hq,hq'⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
    obtain ⟨b,rfl⟩ := (h q (irreducible_iff_prime.mp hq) hq').trans hq'
    rw [pow_succ',map_mul,mul_dvd_mul_iff_left hp.ne_zero] at e
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (right_ne_zero_of_mul ha)
      (fun q hq hq' => h q hq (dvd_mul_of_dvd_right hq' _)) e)

theorem power_detect [IsIntegrallyClosed B] (g : A →+* B)
    {a : A} (ha : PowerFree.Bounded m a)
    (h : ∀ p : A, Prime p → p ∣ a → Prime (g p) ∧ ∀ q : A, Prime q → q ∣ a → p ∣ q)
    (u : Bˣ) (z : F) (e : algebraMap B F (g a) = algebraMap B F u.val * z ^ (m+1)) :
    IsUnit a := by
  by_contra hu
  have h0 := SheafLift.Support.power_free_ne_zero ha
  obtain ⟨p,hp,hp'⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
  have hpr := irreducible_iff_prime.mp hp
  obtain ⟨hg,H⟩ := h p hpr hp'
  have he : z ^ (m+1) = algebraMap B F ((u⁻¹).val * g a) := by
    rw [map_mul,e,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (R := B) (x := z) (_root_.IsIntegral.of_pow (n := m+1) (by omega)
      (by rw [he]; exact isIntegral_algebraMap))
  have ee : g a = u.val * b ^ (m+1) :=
    IsFractionRing.injective B F (by rw [map_mul,map_pow,hb,e])
  have hd := map_dvd g hp'
  rw [ee,u.isUnit.dvd_mul_left] at hd
  refine prime_bound ha hpr (power_lift g hg (m+1) h0 H ?_)
  rw [ee,u.isUnit.dvd_mul_left]
  exact pow_dvd_pow_of_dvd (hg.dvd_of_dvd_pow hd) _

variable [IsIntegral X] [IsIntegral Y]
    [∀ t : X, UniqueFactorizationMonoid (X.presheaf.stalk t)]
    [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]

theorem section_detect (s : Y ⟶ X) (f : X ⟶ Y)
    [IntegralOverDivisors f] [IsDominant f] (hs : s ≫ f = 𝟙 Y)
    {y : Y} (hy : CodimOne y) {a : X.presheaf.stalk (s y)}
    (ha : PowerFree.Bounded m a)
    (h : ∀ (p : X.presheaf.stalk (s y)) (hp : Prime p), p ∣ a →
      f (primePoint hp) ≠ genericPoint Y)
    (u : (Y.presheaf.stalk y)ˣ) (z : Y.functionField)
    (e : algebraMap (Y.presheaf.stalk y) Y.functionField (s.stalkMap y a) =
      algebraMap (Y.presheaf.stalk y) Y.functionField u.val * z ^ (m+1)) :
    IsUnit a := by
  have E : f (s y) = y := congrArg (fun u : Y ⟶ Y => u y) hs
  have H (p : X.presheaf.stalk (s y)) (hp : Prime p) (hd : p ∣ a) :
      f (primePoint hp) = y := by
    have l := (prime_spec hp).map f.continuous
    rw [E] at l
    exact (hy.2 _ l).resolve_left (h _ hp hd)
  apply power_detect (s.stalkMap y).hom ha _ u z e
  intro p hp hd
  refine ⟨vertical_prime s f hs hy.1 hp (H p hp hd),fun q hq hq' => ?_⟩
  have hv := (prime_codim hp).over_divisor f (by rwa [H p hp hd])
    (primePoint hq) ((H q hq hq').trans (H p hp hd).symm)
  exact (prime_assoc hp hq (((prime_codim hq).2 _ hv).resolve_left (prime_codim hp).1)).dvd

end
end ConjectureE.Divisor
