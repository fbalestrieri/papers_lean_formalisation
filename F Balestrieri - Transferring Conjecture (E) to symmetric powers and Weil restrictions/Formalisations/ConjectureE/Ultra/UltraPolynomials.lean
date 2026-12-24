import ConjectureE.Ultra.UltraFiniteFields

/-! # Polynomials in an ultraproduct of finite fields -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {ι : Type} (U : Ultrafilter ι) (F : ι → Type) [∀ i, Field (F i)]

theorem large_card [CharZero (Product U F)] [∀ i, Finite (F i)] (n : ℕ) :
    ∀ᶠ i in U, n < Nat.card (F i) := by
  have hn : mk U F (n.factorial : ∀ i, F i) ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr n.factorial_ne_zero
  filter_upwards [(nonzero_iff U F).mp hn] with i hi
  by_contra! h
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (Nat.card_pos (α := F i)) h
  haveI := Fintype.ofFinite (F i)
  apply hi
  change (n.factorial : F i) = 0
  rw [hm,Nat.cast_mul,Nat.card_eq_fintype_card]
  have e := card_nsmul_eq_zero (x := (1 : F i))
  rw [nsmul_eq_mul,mul_one] at e
  rw [e,zero_mul]

abbrev Polys := Product U (fun i => (F i)[X])

def standard : (Product U F)[X] →+* Polys U F :=
  eval₂RingHom (map U (fun i => (C : F i →+* (F i)[X])))
    (mk U _ (fun i => (X : (F i)[X])))

theorem standard_C (a : Product U F) :
    standard U F (C a) = map U (fun i => (C : F i →+* (F i)[X])) a := eval₂_C ..

theorem standard_X :
    standard U F X = mk U _ (fun i => (X : (F i)[X])) := eval₂_X ..

theorem standard_map (P : (∀ i, F i)[X]) :
    standard U F (P.map (mk U F)) =
      mk U (fun i => (F i)[X]) (fun i => coord P i) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [Polynomial.map_add,map_add,hp,hq,← map_add]
    refine congrArg (mk U _) (funext fun i => ?_)
    symm
    exact Polynomial.map_add _
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,map_mul,map_pow,standard_C,standard_X,map_mk,← map_pow,← map_mul]
    refine congrArg (mk U _) (funext fun i => ?_)
    rw [coord,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
    rfl

theorem standard_coord (P : (Product U F)[X]) :
    ∃ Q : ∀ i, (F i)[X], standard U F P = mk U _ Q ∧
      (∀ᶠ i in U, (Q i).natDegree ≤ P.natDegree) ∧
      (P ≠ 0 → ∀ᶠ i in U, Q i ≠ 0) := by
  obtain ⟨p,hp⟩ := Polynomial.map_surjective _ (onto U F) P
  refine ⟨coord p,hp ▸ standard_map U F p,by rw [← hp]; exact degree_bound U p,?_⟩
  intro hn
  have hc : mk U F (p.coeff P.natDegree) ≠ 0 := by
    rw [← coeff_map,hp]
    exact leadingCoeff_ne_zero.mpr hn
  filter_upwards [(nonzero_iff U F).mp hc] with i hi he
  apply hi
  change Pi.evalRingHom F i (p.coeff P.natDegree) = 0
  rw [← coeff_map,show p.map (Pi.evalRingHom F i) = 0 from he,coeff_zero]

end
end ConjectureE.Ultra
