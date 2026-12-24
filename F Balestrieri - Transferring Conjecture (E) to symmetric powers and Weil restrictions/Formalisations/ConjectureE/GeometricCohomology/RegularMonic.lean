import Mathlib.RingTheory.Regular.Flat

/-! # Monic equations in separate variables form a regular sequence -/

namespace ConjectureE.GeometricCohomology.Parameters
noncomputable section

open RingTheory.Sequence IsLocalRing Polynomial
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {x y : R} {u v : List R}
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {n : ℕ}

theorem monic_step (h : IsWeaklyRegular R u) {p : R[X]} (hp : p.Monic) :
    IsWeaklyRegular R[X] (u.map C ++ [p]) := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
  refine ⟨h.of_flat, ?_⟩
  let I := Ideal.ofList u
  have he : RingHom.ker (mapRingHom (Ideal.Quotient.mk I)) = Ideal.ofList (u.map C) := by
    rw [ker_mapRingHom, Ideal.mk_ker, Ideal.map_ofList]
  rw [← he, Ideal.smul_eq_mul, Ideal.mul_top,
    isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro q hq
  rw [RingHom.mem_ker, smul_eq_mul, map_mul] at hq
  exact ((hp.map (Ideal.Quotient.mk I)).mul_right_eq_zero_iff).mp hq

theorem regular_equiv {S : Type} [CommRing S] (f : R ≃+* S) (u : List R) :
    IsWeaklyRegular R u ↔ IsWeaklyRegular S (u.map f) :=
  f.toAddEquiv.isWeaklyRegular_congr <| List.forall₂_map_right_iff.mpr <|
    List.forall₂_same.mpr fun r _ x => map_mul f r x

variable (P : Fin n → k[X])

/-- The order puts the zeroth variable last, for the induction using
the polynomial ring in that variable. -/
def equations : List (MvPolynomial (Fin n) k) :=
  (List.ofFn fun i => aeval (MvPolynomial.X i) (P i)).reverse

theorem equations_succ (Q : Fin (n+1) → k[X]) :
    (equations Q).map (MvPolynomial.finSuccEquiv k n) =
    (equations (fun i : Fin n => Q i.succ)).map C ++
      [(Q 0).map (algebraMap k (MvPolynomial (Fin n) k))] := by
  simp only [equations, List.ofFn_succ, List.reverse_cons, List.map_append,
    List.map_singleton, List.map_reverse, List.map_ofFn, Function.comp_def,
    ← aeval_algHom_apply, MvPolynomial.finSuccEquiv_X_zero,
    MvPolynomial.finSuccEquiv_X_succ, aeval_X_left_eq_map]
  simp only [← CAlgHom_apply (R := k), aeval_algHom_apply]

theorem regular_monic (h : ∀ i, (P i).Monic) :
    IsWeaklyRegular (MvPolynomial (Fin n) k) (equations P) := by
  induction n with
  | zero => simp [equations]
  | succ n ih =>
    rw [regular_equiv (MvPolynomial.finSuccEquiv k n).toRingEquiv]
    change IsWeaklyRegular _ ((equations P).map (MvPolynomial.finSuccEquiv k n))
    rw [equations_succ]
    exact monic_step (ih _ (fun i => h i.succ)) ((h 0).map _)

end
end ConjectureE.GeometricCohomology.Parameters
