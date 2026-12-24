import ConjectureEGeometry.MarkedIncidence

/-! # A monic equation on the distinct-point locus

For a coordinate a that separates the geometric points, the marked coordinate has
characteristic polynomial ∏(T-aⱼ). Lagrange interpolation, after clearing the
discriminant, expresses every function invariant under the point stabilizer as a
polynomial in the marked coordinate with fully invariant coefficients.
-/
open Polynomial
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "B" => ProductAlgebra k A ι
local notation "D" => invariantRing k A ι

variable (i : ι) (a : A)
private abbrev c (j : ι) : B := coord k A ι j a

def derivativeFactor (j : ι) : B := ∏ l ∈ Finset.univ.erase j, (c (k := k) a j - c (k := k) a l)

theorem permute_factor (σ : Equiv.Perm ι) (j : ι) :
    permute σ (derivativeFactor (k := k) a j) = derivativeFactor (k := k) a (σ j) := by
  simp only [derivativeFactor, map_prod, map_sub, c, permute_coord]
  exact Finset.prod_equiv σ (by simp) (by simp)

/-- The product of the pairwise differences at each root is fully symmetric. -/
def discriminant : D := ⟨∏ j : ι, derivativeFactor (k := k) a j, fun σ => by
  rw [map_prod]
  exact Fintype.prod_equiv σ _ _ (permute_factor (k := k) a σ)⟩

private def orbitPolynomial : Polynomial B := ∏ j : ι, (X - C (c (k := k) a j))

private theorem orbitPolynomial_fixed (σ : Equiv.Perm ι) :
    (orbitPolynomial (k := k) (ι := ι) a).map (permute σ).toRingHom = orbitPolynomial (k := k) a := by
  simp only [orbitPolynomial, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, c, permute_coord]
  exact Fintype.prod_equiv σ _ _ (by simp)

/-- Any invariant polynomial descends coefficient by coefficient to the invariant ring. -/
private theorem polynomial_descends (P : Polynomial B)
    (fixed : ∀ σ : Equiv.Perm ι, P.map (permute σ).toRingHom = P) :
    ∃ Q : Polynomial D, Q.map (algebraMap D B) = P := by
  apply (Polynomial.lifts_iff_coeff_lifts (f := algebraMap D B) P).mpr
  intro n
  exact ⟨⟨P.coeff n, fun σ => by simpa using congrArg (fun Q : Polynomial B => Q.coeff n) (fixed σ)⟩, rfl⟩

def characteristic : Polynomial D :=
  (polynomial_descends (orbitPolynomial (k := k) a) (orbitPolynomial_fixed (k := k) a)).choose

theorem characteristic_map : (characteristic (k := k) (ι := ι) a).map (algebraMap D B) = orbitPolynomial (k := k) a :=
  (polynomial_descends _ (orbitPolynomial_fixed (k := k) a)).choose_spec

theorem characteristic_monic : (characteristic (k := k) (ι := ι) a).Monic := by
  apply Polynomial.monic_of_injective (f := algebraMap D B) Subtype.val_injective
  rw [characteristic_map]
  exact Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (c (k := k) a j))

theorem characteristic_degree [Nontrivial B] : (characteristic (k := k) (ι := ι) a).natDegree = Fintype.card ι := by
  rw [← Polynomial.natDegree_map_eq_of_injective (f := algebraMap D B) Subtype.val_injective, characteristic_map]
  simp [orbitPolynomial]

private def markedAt (y : markedRing k A ι i) (j : ι) : B := permute (Equiv.swap i j) y.val

private theorem markedAt_perm (y : markedRing k A ι i) (σ : Equiv.Perm ι) (j : ι) :
    permute σ (markedAt i y j) = markedAt i y (σ j) := by
  let e := Equiv.swap i (σ j)
  let h := e⁻¹ * σ * Equiv.swap i j
  have fixes : h i = i := by simp [h,e]
  have hy : permute h y.val = y.val := y.property h fixes
  have eq : σ * Equiv.swap i j = e * h := by simp [h, ← mul_assoc]
  change permute σ (permute (Equiv.swap i j) y.val) = permute e y.val
  calc
    _ = permute (σ * Equiv.swap i j) y.val := (DFunLike.congr_fun (permute_mul k A ι σ _) y.val).symm
    _ = permute (e * h) y.val := congrArg (fun τ => permute τ y.val) eq
    _ = permute e (permute h y.val) := DFunLike.congr_fun (permute_mul k A ι e h) y.val
    _ = _ := congrArg (permute e) hy

private def congruenceTerm (y : markedRing k A ι i) (j : ι) : Polynomial B :=
  C (markedAt i y j * ∏ l ∈ Finset.univ.erase j, derivativeFactor (k := k) a l) *
    ∏ l ∈ Finset.univ.erase j, (X - C (c (k := k) a l))

private theorem permute_term (y : markedRing k A ι i) (σ : Equiv.Perm ι) (j : ι) :
    (congruenceTerm i a y j).map (permute σ).toRingHom = congruenceTerm i a y (σ j) := by
  simp only [congruenceTerm, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_prod, markedAt_perm, permute_factor, c, permute_coord]
  have df : (∏ l ∈ Finset.univ.erase j, C (derivativeFactor (k := k) a (σ l))) =
      ∏ l ∈ Finset.univ.erase (σ j), C (derivativeFactor (k := k) a l) :=
    Finset.prod_equiv σ (by simp) (by simp)
  have xp : (∏ l ∈ Finset.univ.erase j, (X - C (coord k A ι (σ l) a))) =
      ∏ l ∈ Finset.univ.erase (σ j), (X - C (coord k A ι l a)) :=
    Finset.prod_equiv σ (by simp) (by simp)
  rw [df, xp]

private theorem eval_interpolant (y : markedRing k A ι i) :
    (∑ j, congruenceTerm i a y j).eval (c (k := k) a i) = (discriminant (k := k) a : D).val * y.val := by
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i]
  · simp only [congruenceTerm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, markedAt, Equiv.swap_self, show Equiv.refl ι = (1 : Equiv.Perm ι) from rfl, permute_one, AlgHom.id_apply]
    change (y.val * _) * derivativeFactor (k := k) a i = _ * y.val
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ _), mul_comm]
    rfl
  · intro j _ hji
    have mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩
    simp only [congruenceTerm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    have hz : (∏ l ∈ Finset.univ.erase j, (c (k := k) a i - c (k := k) a l)) = 0 :=
      Finset.prod_eq_zero mem (sub_self _)
    rw [hz, mul_zero]
  · simp

/-- After multiplying by the symmetric discriminant, every marked function
is expressed by a polynomial in the selected coordinate over the symmetric ring. -/
theorem exists_interpolating_polynomial (y : markedRing k A ι i) :
    ∃ P : Polynomial D, (P.map (algebraMap D B)).eval (c (k := k) a i) = (discriminant (k := k) a : D).val * y.val := by
  let W := ∑ j, congruenceTerm i a y j
  obtain ⟨P,hP⟩ := polynomial_descends W (by
    intro σ
    rw [show W = ∑ j, congruenceTerm i a y j from rfl, Polynomial.map_sum]
    exact Fintype.sum_equiv σ _ _ (permute_term i a y σ))
  exact ⟨P, hP ▸ eval_interpolant i a y⟩

end
end ConjectureEGeometry.AffineSymmetricPower
