import Transfer.Primary
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.GroupTheory.OrderOfElement

/-!
# Removing the prime-to-P part of a pairing

Instead of choosing a splitting of the primary subgroups, repeat powers
of a multiple of the modulus in the finite monoid of residues modulo e.
-/

namespace ConjectureE.Transfer

/-- A positive integer supported on P divides a power of its product. -/
theorem dvd_product_power {P : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (primes : ∀ l : ℕ, Nat.Prime l → l ∣ d → l ∈ P) :
    ∃ r : ℕ, d ∣ (P.prod id) ^ r := by
  induction d using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨0,one_dvd _⟩
  | prime l hl =>
    refine ⟨1,?_⟩
    rw [pow_one]
    exact Finset.dvd_prod_of_mem id (primes l hl (dvd_refl _))
  | mul a b ha hb =>
    obtain ⟨i,hi⟩ := ha (Nat.pos_of_mul_pos_right hd)
      (fun l hl h => primes l hl (dvd_mul_of_dvd_left h b))
    obtain ⟨j,hj⟩ := hb (Nat.pos_of_mul_pos_left hd)
      (fun l hl h => primes l hl (dvd_mul_of_dvd_right h a))
    exact ⟨i+j,by rw [pow_add]; exact Nat.mul_dvd_mul hi hj⟩

/-- A pairing vanishing on constants and on P-primary classes is fixed
by multiplication by a suitable multiple of d, for d supported on P. -/
theorem primary_multiplier {B A : Type*} [AddCommGroup B] [AddCommGroup A]
    (f : B →+ A) {P : Finset ℕ} (hP : ∀ b, Primary P b → f b = 0)
    {e : ℕ} (he : 0 < e) (bound : ∀ b, ∃ r, f b = f r ∧ e • r = 0)
    {d : ℕ} (hd : 0 < d) (primes : ∀ l : ℕ, Nat.Prime l → l ∣ d → l ∈ P) :
    ∃ k : ℕ, ∀ b, f b = (d*k) • f b := by
  obtain ⟨s,hs⟩ := dvd_product_power hd primes
  let t := (P.prod id)^s
  obtain ⟨i,j,hij,eq⟩ := (Set.finite_Iio e).exists_lt_map_eq_of_forall_mem
    (f := fun m : ℕ => t^m % e) (fun _ => Nat.mod_lt _ he)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hij
  have hc : i.succ + c = i + (c+1) := by omega
  rw [hc] at eq
  have hdiv : d ∣ t^(c+1) := by rw [pow_succ]; exact dvd_mul_of_dvd_right hs _
  obtain ⟨k,hk⟩ := hdiv
  refine ⟨k,fun b => ?_⟩
  obtain ⟨r,hb,hr⟩ := bound b
  have hmod : t^i ≡ t^(i+(c+1)) [MOD e] := eq
  have hsmul : t^i • r = t^(i+(c+1)) • r :=
    nsmul_eq_nsmul_iff_modEq.mpr (hmod.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hr))
  have hprim : Primary P (r - t^(c+1) • r) := by
    refine ⟨s*i,?_⟩
    rw [pow_mul,smul_sub,← mul_smul,← pow_add]
    exact sub_eq_zero.mpr hsmul
  have h := hP _ hprim
  rw [map_sub,map_nsmul] at h
  rw [hb,← hk]
  exact sub_eq_zero.mp h

end ConjectureE.Transfer
