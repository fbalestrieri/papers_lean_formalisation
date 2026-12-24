import ConjectureE.PrimeDensity.CyclicNormClasses
import ConjectureE.SheafLift.FieldDefects

/-! # Cyclic factor sets and the norm obstruction -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

namespace Cyclic
variable {n : ℕ} [NeZero n] {G : Type} [Group G]

abbrev Label (n : ℕ) := Multiplicative (ZMod n)

def digit (g : Label n) : ℕ := g.toAdd.val

def carry (g h : Label n) : ℕ := (digit g + digit h) / n

theorem carry_eq (g h : Label n) : digit (g*h) + n * carry g h = digit g + digit h := by
  change (g.toAdd + h.toAdd).val + _ = _
  rw [ZMod.val_add]
  exact Nat.mod_add_div _ _

theorem carry_assoc (g h l : Label n) :
    carry h l + carry g (h*l) = carry g h + carry (g*h) l := by
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos n)
  rw [Nat.mul_add,Nat.mul_add]
  have h₁ := carry_eq g h
  have h₂ := carry_eq h l
  have h₃ := carry_eq g (h*l)
  have h₄ := carry_eq (g*h) l
  rw [mul_assoc] at h₄
  omega

theorem sum_carry [Fintype G] (e : G ≃* Label n) (h : G) :
    ∑ g : G, carry (e g) (e h) = digit (e h) := by
  have eq : Fintype.card G = n :=
    (Fintype.card_congr (e.toEquiv.trans Multiplicative.toAdd)).trans (ZMod.card n)
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (g : G) _ => carry_eq (e g) (e h))
  have sub : ∑ g : G, digit (e g * e h) = ∑ g : G, digit (e g) :=
    Fintype.sum_equiv (Equiv.mulRight h) _ _ (by intro x; simp)
  rw [Finset.sum_add_distrib,sub,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,eq,smul_eq_mul] at H
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos n) (Nat.add_left_cancel H)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem norm_of_split [Fintype Gal(K/k)] (e : Gal(K/k) ≃* Label n)
    (hn : 1 < n) (u : Kˣ) (hu : Tsen.Split (fun g h => u ^ carry (e g) (e h))) :
    ∃ x : K, (∏ g : Gal(K/k), g x) = u.val := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨h,hh⟩ := e.surjective (Multiplicative.ofAdd 1)
  have one : digit (e h) = 1 := by
    rw [hh]
    exact (ZMod.val_one_eq_one_mod n).trans (Nat.mod_eq_of_lt hn)
  refine ⟨(a h).val,?_⟩
  have prod : ∏ g : Gal(K/k), (a (g*h)).val = ∏ g, (a g).val :=
    Fintype.prod_equiv (Equiv.mulRight h) _ _ (fun g => rfl)
  have H := Finset.prod_congr (s₁ := Finset.univ) rfl (fun g _ => ha g h)
  simp only [Units.val_pow_eq_pow_val,Finset.prod_mul_distrib,prod,
    Finset.prod_pow_eq_pow_sum,sum_carry,one,pow_one] at H
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun g _ => (a g).ne_zero)) H

theorem difference {X : Scheme.{0}} {A : Ab X} {T : X.Etale}
    {r : G → (T ⟶ T)} {z z' : Sec (two A) T} {c d : G → G → Sec A T}
    (h : HasDefect A r z c) (h' : HasDefect A r z' d) :
    HasDefect A r (z-z') (fun g l => c g l - d g l) := by
  obtain ⟨y,b,hy,hb,e⟩ := h
  obtain ⟨y',b',hy',hb',e'⟩ := h'
  refine ⟨y-y',fun g => b g - b' g,by rw [map_sub,hy,hy'],fun g => ?_,fun g l => ?_⟩
  · rw [map_sub,hb,hb',map_sub]; abel
  rw [map_sub,e,e',map_sub,sub_sub_sub_comm,add_sub_add_comm]

variable [FiniteDimensional k K] [IsGalois k K]

theorem norm_of_equal [Fintype Gal(K/k)] (e : Gal(K/k) ≃* Label n)
    (hn : 1 < n) {a : FieldH2 k} {u v : Kˣ}
    (h : FieldDefect a (fun g l => u ^ carry (e g) (e l)))
    (h' : FieldDefect a (fun g l => v ^ carry (e g) (e l))) :
    ∃ x : K, (∏ g : Gal(K/k), g x) = u.val / v.val := by
  rw [← Units.val_div_eq_div_val]
  apply norm_of_split e hn (u/v)
  apply (show FieldDefect (a-a) (fun g l => (u/v) ^ carry (e g) (e l)) from ?_).zero_iff.mp
  · exact sub_self _
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨y,hy,h'⟩ := h'
  refine ⟨x-y,(map_sub (cohomMap _) x y).trans (congrArg₂ (· - ·) hx hy),?_⟩
  simp_rw [map_sub,div_pow,unit_div]
  exact difference h h'

/-- Distinguish infinitely many classes by their specializations on a
single connected cyclic fibre. -/
theorem infinite_defects [NumberField k] [NumberField K]
    (e : Gal(K/k) ≃* Label n) (hn : 1 < n) {A : Type*} (f : Nat.Primes → A)
    (b : Nat.Primes → FieldH2 k) (hb : ∀ p : Nat.Primes, ∃ u : Kˣ,
      u.val = p.val ∧ FieldDefect (b p) (fun g l => u ^ carry (e g) (e l)))
    (eq : ∀ p q, f p = f q → b p = b q) : Infinite A := by
  letI := Fintype.ofFinite Gal(K/k)
  haveI : IsCyclic Gal(K/k) := e.isCyclic.mpr inferInstance
  haveI : Nontrivial Gal(K/k) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_congr (e.toEquiv.trans Multiplicative.toAdd),ZMod.card]
    exact hn)
  let ρ : Gal(K/k) →* Gal(K/ℚ) :=
    { toFun := fun g => g.restrictScalars ℚ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  apply PrimeDensity.infinite_classes ρ f
  intro p q hpq
  obtain ⟨u,eu,hu⟩ := hb p
  obtain ⟨v,ev,hv⟩ := hb q
  rw [← eq p q hpq] at hv
  rw [← eu,← ev]
  exact norm_of_equal e hn hu hv

end Cyclic

end
end ConjectureE.SheafLift
