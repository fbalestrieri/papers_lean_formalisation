import ConjectureE.Implicit.ImplicitCoefficients
import ConjectureE.Ultra.PlaneHeight

/-! # Polynomial identities with bounded coefficients in a monogenic algebra -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
variable {R S I : Type} [CommRing R] [CommRing S] [Algebra R[X] S] (b : PowerBasis R[X] S)

def Slim (n : ℕ) (g : MvPolynomial I S) := ∀ m, Bound b n (coeff m g)

abbrev Cost (k : ℕ) := ∀ {y z : S} {m n}, Bound b m y → Bound b n z → Bound b (m+n+k) (y*z)

variable {b} {g h : MvPolynomial I S} {m n k : ℕ}

theorem bound_zero : Bound b n 0 := by
  intro i
  simp

theorem Slim.mono (hg : Slim b n g) (le : n ≤ m) : Slim b m g :=
  fun i => (hg i).mono le

theorem Slim.add (hg : Slim b n g) (hh : Slim b n h) : Slim b n (g+h) := by
  intro i
  rw [coeff_add]
  exact (hg i).add (hh i)

theorem Slim.sub (hg : Slim b n g) (hh : Slim b n h) : Slim b n (g-h) := by
  intro i
  rw [coeff_sub]
  exact (hg i).sub (hh i)

theorem Slim.sum {J : Type} (s : Finset J) (v : J → MvPolynomial I S)
    (hv : ∀ i ∈ s, Slim b n (v i)) : Slim b n (∑ i ∈ s, v i) := by
  intro m
  rw [coeff_sum]
  exact Bound.sum _ _ fun i hi => hv i hi m

theorem Slim.const {z : S} (hz : Bound b n z) : Slim b n (C z : MvPolynomial I S) := by
  classical
  intro m
  rw [coeff_C]
  split
  · exact hz
  exact bound_zero

theorem Slim.variable_mul {z : S} (hz : Bound b n z) (j : I) :
    Slim b n (C z * X j) := by
  classical
  intro m
  rw [coeff_mul_X']
  split
  · exact Slim.const hz _
  exact bound_zero

theorem Slim.mul (cost : Cost b k) (hg : Slim b m g) (hh : Slim b n h) :
    Slim b (m+n+k) (g*h) := by
  classical
  intro i
  rw [coeff_mul]
  exact Bound.sum _ _ fun _ _ => cost (hg _) (hh _)

theorem Slim.pow [Nontrivial S] (cost : Cost b k) (hg : Slim b n g) (l : ℕ) :
    Slim b (l * (n+k)) (g^l) := by
  induction l with
  | zero =>
    rw [pow_zero,zero_mul,← map_one (C : S →+* MvPolynomial I S)]
    exact Slim.const (bound_one b)
  | succ l ih =>
    rw [pow_succ,Nat.succ_mul,← add_assoc]
    exact Slim.mul cost ih hg

theorem Slim.scale {P : R[X]} (hp : P.natDegree ≤ m) (hg : Slim b n g) :
    Slim b (m+n) (C (base R S P) * g) := by
  intro i
  rw [coeff_C_mul]
  exact (hg i).mul_base hp

variable (b)

abbrev Grid (n : ℕ) := Fin (n+1) × Fin b.dim

def part (j : Grid b n) : S →+ R :=
  (Polynomial.lcoeff R j.1.val).toAddMonoidHom.comp (coef b j.2).toAddMonoidHom

def axis (e : ℕ) (i : Fin b.dim) := x R S ^ e * b.basis i

theorem axis_bound (e : ℕ) (i : Fin b.dim) : Bound b e (axis b e i) :=
  (bound_basis b i).mul_x e

theorem part_axis (j : Grid b n) (e : ℕ) (i : Fin b.dim) :
    part b j (axis b e i) = if j.1.val = e ∧ j.2 = i then 1 else 0 := by
  change (coef b j.2 _).coeff _ = _
  rw [axis,x,← map_pow,coef_mul_base,coef_basis]
  split <;> simp_all [Polynomial.coeff_X_pow,eq_comm]

theorem part_scalar (j : Grid b n) (r : R) (z : S) :
    part b j (base R S (Polynomial.C r) * z) = r * part b j z := by
  change (coef b j.2 _).coeff _ = _
  rw [coef_mul_base,Polynomial.coeff_C_mul]
  rfl

theorem expand_grid {z : S} (hz : Bound b n z) :
    ∑ i : Grid b n, (base R S (Polynomial.C (part b i z))) * axis b i.1.val i.2 = z := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Eq.trans ?_ (expand b z)
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (coef b i z) (Nat.lt_succ_of_le (hz i)),
    Finset.sum_range,map_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul,map_pow,mul_assoc]; rfl

theorem expand_slim (g : MvPolynomial (Grid b n) S) (hg : Slim b n g) :
    ∑ i : Grid b n, C (axis b i.1.val i.2) *
      MvPolynomial.map ((base R S).comp Polynomial.C) (component (part b i) g) = g :=
  reconstruct g _ _ _ (fun m => expand_grid b (hg m))

/-- The coefficient equations imply the identity in every test ring,
including the function field of any component of the plane curve. -/
theorem vanish (g : MvPolynomial (Grid b n) S) (hg : Slim b n g)
    {B A : Type} [CommRing B] [CommRing A] (s : MvPolynomial (Grid b n) R →+* B)
    (hs : ∀ i : Grid b n, s (component (part b i) g) = 0)
    (φ : S →+* A) (f : B →+* A) (hc : φ.comp ((base R S).comp Polynomial.C) = f.comp (s.comp C)) :
    eval₂Hom φ (fun i => f (s (X i))) g = 0 := by
  let t := eval₂Hom φ (fun i => f (s (X i)))
  have eq : t.comp (MvPolynomial.map ((base R S).comp Polynomial.C)) = f.comp s := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,map_C]
      exact (eval₂Hom_C _ _ _).trans (DFunLike.congr_fun hc a)
    intro i
    rw [RingHom.comp_apply,map_X]
    simp [t]
  change t g = 0
  conv_lhs => rw [← expand_slim b g hg]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_mul,← RingHom.comp_apply t (MvPolynomial.map _),eq,RingHom.comp_apply,hs,map_zero,mul_zero]

end
end ConjectureE.Implicit
