import ConjectureE.Ultra.PencilFields

/-! # Clearing regular denominators on the square of a generic section -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Pencil
variable {S : Type} [CommRing S]

def Clear (D : Subring S) (z : S) :=
  ∃ a : S, a ∈ D ∧ IsRegular a ∧ a*z ∈ D

namespace Clear
variable {D : Subring S} {u v : S}

theorem mem (h : u ∈ D) : Clear D u := ⟨1,D.one_mem,isUnit_one.isRegular,by rwa [one_mul]⟩

theorem add (h : Clear D u) (k : Clear D v) : Clear D (u+v) := by
  obtain ⟨a,ha,ra,ea⟩ := h
  obtain ⟨b,hb,rb,eb⟩ := k
  refine ⟨a*b,D.mul_mem ha hb,ra.mul rb,?_⟩
  rw [mul_add,mul_assoc a b v,mul_comm a b,mul_assoc]
  exact D.add_mem (D.mul_mem hb ea) (D.mul_mem ha eb)

theorem mul (h : Clear D u) (k : Clear D v) : Clear D (u*v) := by
  obtain ⟨a,ha,ra,ea⟩ := h
  obtain ⟨b,hb,rb,eb⟩ := k
  refine ⟨a*b,D.mul_mem ha hb,ra.mul rb,?_⟩
  rw [mul_mul_mul_comm]
  exact D.mul_mem ea eb

theorem inv (h : Clear D u) (e : u*v = 1) : Clear D v := by
  obtain ⟨a,ha,ra,ea⟩ := h
  exact ⟨a*u,ea,ra.mul (IsUnit.of_mul_eq_one _ e).isRegular,by rwa [mul_assoc,e,mul_one]⟩

theorem pow (h : Clear D u) (n : ℕ) : Clear D (u^n) := by
  induction n with
  | zero => rw [pow_zero]; exact mem D.one_mem
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem eq_zero {T : Type} [CommRing T] (f : S →+* T)
    (hf : ∀ a ∈ D, f a = 0 → a = 0) (h : Clear D u) (hu : f u = 0) : u = 0 := by
  obtain ⟨a,_,ra,ea⟩ := h
  exact ra.1 ((hf _ ea (by rw [map_mul,hu,mul_zero])).trans (mul_zero a).symm)

theorem line {L : Type} [Field L] (f : Line L →+* S)
    (hc : ∀ a, f (coeff L a) ∈ D) (hs : Clear D (f (slope L))) (z : Line L) :
    Clear D (f z) := by
  have hp (p : L[X]) : Clear D (f (embed L p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,← coeff_apply,map_pow,map_pow]
      exact (mem (hc a)).mul (hs.pow n)
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective L[X] z
  have hn : embed L q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hq)
  rw [div_eq_mul_inv,map_mul]
  exact (hp p).mul ((hp q).inv (by rw [← map_mul,mul_inv_cancel₀ hn,map_one]))

end Clear

end Pencil
end
end ConjectureE.Ultra
