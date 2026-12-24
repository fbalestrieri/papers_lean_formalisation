import ConjectureE.SheafLift.HyperplaneClass

/-! # A common exponent for the transition functions on the projective torus -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Projective
open ProjectiveSpace ConjectureEGeometry.AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

variable {ι : Type}

theorem power_separate (k : Type) [Field k] [CharZero k]
    {a b : ℤ} (h : ∀ t : kˣ, t ^ a = t ^ b) : a = b := by
  let t : kˣ := Units.mk0 2 two_ne_zero
  have hn : ¬IsOfFinOrder t := by
    intro ht
    obtain ⟨m,hm,he⟩ := ht.exists_pow_eq_one
    have e : (2 : k) ^ m = 1 := congrArg Units.val he
    have E : (2 : ℕ) ^ m = 1 := by exact_mod_cast e
    exact (one_lt_pow₀ (by decide : (1 : ℕ) < 2) hm.ne').ne' E
  have hd : (orderOf t : ℤ) ∣ a - b :=
    orderOf_dvd_iff_zpow_eq_one.mpr (by rw [zpow_sub,h t,mul_inv_cancel])
  rw [orderOf_eq_zero hn, Nat.cast_zero,zero_dvd_iff] at hd
  exact sub_eq_zero.mp hd

def PowerRule (c : ι → ι → kˣ) (m : ι → ι → ℤ) : Prop :=
  ∀ (w : ι → kˣ) (i j l : ι), (c i j * (w j / w i) ^ m i j) *
    (c j l * (w l / w j) ^ m j l) = c i l * (w l / w i) ^ m i l

variable {c : ι → ι → kˣ} {m : ι → ι → ℤ}

theorem PowerRule.constants (h : PowerRule c m) (i j l : ι) :
    c i j * c j l = c i l := by
  simpa only [div_self',one_zpow,mul_one] using h (fun _ => 1) i j l

theorem PowerRule.step [CharZero k] (h : PowerRule c m) (i j l : ι)
    (hi : i ≠ j) (hl : l ≠ j) : m i j = m j l := by
  classical
  apply power_separate k
  intro t
  have e := h (fun a => if a = j then t else 1) i j l
  simp only [hi,hl,if_false,if_true,div_one,one_div,inv_zpow,one_zpow,mul_one] at e
  rw [mul_mul_mul_comm,h.constants] at e
  have E := e.trans (mul_one (c i l)).symm
  exact mul_inv_eq_one.mp (mul_left_cancel E)

theorem PowerRule.common [CharZero k] (h : PowerRule c m) :
    ∃ r : ℤ, ∀ i j, i ≠ j → m i j = r := by
  by_cases e : ∃ a b : ι, a ≠ b
  · obtain ⟨a,b,hab⟩ := e
    refine ⟨m a b,fun i j hij => ?_⟩
    by_cases hi : j = a
    · subst j
      exact h.step i a b hij hab.symm
    exact (h.step i j a hij (Ne.symm hi)).trans (h.step j a b hi hab.symm)
  exact ⟨0,fun i j hij => False.elim (e ⟨i,j,hij⟩)⟩

end
end ConjectureE.SheafLift.Projective
