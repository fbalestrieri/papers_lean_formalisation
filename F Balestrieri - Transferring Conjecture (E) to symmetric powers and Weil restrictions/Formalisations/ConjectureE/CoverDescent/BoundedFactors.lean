import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finsupp.Interval
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Specializing factorizations with marked evaluations -/

open MvPolynomial
namespace ConjectureE.CoverDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 300000
set_option maxRecDepth 3500

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
variable {K E : Type} [Field K] [Field E]
variable {ι σ : Type} [Fintype σ]

/-- For bounded degrees one can put a whole family of polynomials
into a single polynomial over a product ring. -/
theorem pack (d : ℕ) (f : ι → MvPolynomial σ K) (h : ∀ i, (f i).totalDegree ≤ d) :
    ∃ F : MvPolynomial σ (ι → K), ∀ i, map (Pi.evalRingHom (fun _ : ι => K) i) F = f i := by
  classical
  let v : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => d)
  let s := Finset.Iic v
  have sub (i) : (f i).support ⊆ s := by
    intro m hm
    exact Finset.mem_Iic.mpr fun j =>
      (monomial_le_degreeOf j hm).trans ((degreeOf_le_totalDegree _ _).trans (h i))
  refine ⟨∑ m ∈ s, monomial m (fun i => coeff m (f i)),fun i => ?_⟩
  rw [map_sum]
  simp only [map_monomial,Pi.evalRingHom_apply]
  refine Eq.trans ?_ (as_sum (f i)).symm
  symm
  apply Finset.sum_subset (sub i)
  intro x _ hx
  rw [notMem_support_iff.mp hx,map_zero]

omit [Fintype σ] in
theorem pack_factor (F : MvPolynomial σ R) (r : ι → R →+* K)
    {P Q : MvPolynomial σ (ι → K)}
    (h : ∀ i, map (r i) F = map (Pi.evalRingHom (fun _ : ι => K) i) P * map (Pi.evalRingHom (fun _ : ι => K) i) Q) :
    map (Pi.ringHom r) F = P * Q := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_map]
  funext i
  have H := h i
  rw [← map_mul] at H
  have e := congrArg (fun p : MvPolynomial σ K => coeff m p) H
  simp only [coeff_map] at e
  exact e

/-- A field-valued point of the product ring which remains injective
on the base, obtained by taking a prime disjoint from nonzero scalars. -/
theorem generic_quotient [IsDomain R] (r : R →+* B) (h : Function.Injective r) :
    ∃ (E : Type) (_ : Field E) (u : B →+* E), Function.Injective (u.comp r) := by
  obtain ⟨P,_,hp,hle⟩ := Ideal.exists_ideal_comap_le_prime (f := r)
    (⊥ : Ideal R) (⊥ : Ideal B) (Ideal.comap_bot_of_injective r h).le
  let C := B ⧸ P
  let u := (algebraMap C (FractionRing C)).comp (Ideal.Quotient.mk P)
  refine ⟨FractionRing C,inferInstance,u,?_⟩
  intro x y he
  have eq : Ideal.Quotient.mk P (r x) = Ideal.Quotient.mk P (r y) :=
    IsFractionRing.injective C (FractionRing C) he
  apply sub_eq_zero.mp
  apply hle
  rw [Ideal.mem_comap,← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_sub,eq,sub_self]

omit [Fintype σ] in
theorem map_evaluation (u : A →+* B) (v : R →+* A) (z : σ → A)
    (F : MvPolynomial σ R) :
    u (eval₂Hom v z F) = eval₂Hom (u.comp v) (u ∘ z) F := by
  have eq : u.comp (eval₂Hom v z) = eval₂Hom (u.comp v) (u ∘ z) := by
    ext x <;> simp
  exact DFunLike.congr_fun eq F

omit [Fintype σ] in
theorem pack_unit (z : σ → A) (x : ι → A →+* K) (P : MvPolynomial σ (ι → K))
    (h : ∀ i, eval (x i ∘ z) (map (Pi.evalRingHom (fun _ : ι => K) i) P) ≠ 0) :
    IsUnit (eval (Pi.ringHom x ∘ z) P) := by
  apply Pi.isUnit_iff.mpr
  intro i
  apply isUnit_iff_ne_zero.mpr
  let e := Pi.evalRingHom (fun _ : ι => K) i
  have eq : e.comp (eval (Pi.ringHom x ∘ z)) = (eval (x i ∘ z)).comp (map e) := by
    ext a <;> simp [e]
  change e (eval _ P) ≠ 0
  rw [← RingHom.comp_apply,eq,RingHom.comp_apply]
  exact h i

/-- Two points in distinct parts of a hypersurface, witnessed by
a decomposition with each factor nonzero at one marked point. -/
def SeparatedFactors (i : R →+* A) (F : MvPolynomial σ R) (z : σ → A)
    (r : R →+* K) : Prop :=
  ∃ (x y : A →+* K) (P Q : MvPolynomial σ K),
    x.comp i = r ∧ y.comp i = r ∧ map r F = P * Q ∧
    eval (x ∘ z) P ≠ 0 ∧ eval (y ∘ z) Q ≠ 0

/-- A dense set of bad specializations gives a bad point over a field
containing R. Bounded degrees make the two factors honest polynomials
over the product ring. Their marked values are units there. -/
theorem pack_bad [IsDomain R] (i : R →+* A) (F : MvPolynomial σ R) (z : σ → A)
    (r : ι → R →+* K) (inj : Function.Injective (Pi.ringHom r))
    (h : ∀ t, SeparatedFactors i F z (r t)) :
    ∃ (E : Type) (_ : Field E) (j : R →+* E),
      Function.Injective j ∧ SeparatedFactors i F z j := by
  choose x y p q hx hy he hp hq using h
  have bound (t : ι) : (p t).totalDegree + (q t).totalDegree ≤ F.totalDegree := by
    have h₁ : p t ≠ 0 := fun h => hp t (by rw [h,map_zero])
    have h₂ : q t ≠ 0 := fun h => hq t (by rw [h,map_zero])
    rw [← totalDegree_mul_of_isDomain h₁ h₂,← he]
    exact Finset.sup_mono (support_map_subset (r t) F)
  obtain ⟨P,hP⟩ := pack F.totalDegree p (fun t => (Nat.le_add_right ..).trans (bound t))
  obtain ⟨Q,hQ⟩ := pack F.totalDegree q (fun t => (Nat.le_add_left ..).trans (bound t))
  have eq := pack_factor F r (P := P) (Q := Q) fun t => by rw [he,hP,hQ]
  have hPu := pack_unit z x P (fun t => by rw [hP]; exact hp t)
  have hQu := pack_unit z y Q (fun t => by rw [hQ]; exact hq t)
  obtain ⟨E,_,u,hu⟩ := generic_quotient _ inj
  refine ⟨E,inferInstance,_,hu,u.comp (Pi.ringHom x),u.comp (Pi.ringHom y),map u P,map u Q,
    ?_,?_,?_,?_,?_⟩
  · rw [RingHom.comp_assoc]
    exact congrArg (u.comp ·) (RingHom.ext fun a => funext fun t => DFunLike.congr_fun (hx t) a)
  · rw [RingHom.comp_assoc]
    exact congrArg (u.comp ·) (RingHom.ext fun a => funext fun t => DFunLike.congr_fun (hy t) a)
  · rw [← map_map,eq,map_mul]
  · have H : u.comp (eval (Pi.ringHom x ∘ z)) =
        (eval (u.comp (Pi.ringHom x) ∘ z)).comp (map u) := by ext a <;> simp
    rw [← RingHom.comp_apply,← H,RingHom.comp_apply]
    exact (hPu.map u).ne_zero
  · have H : u.comp (eval (Pi.ringHom y ∘ z)) =
        (eval (u.comp (Pi.ringHom y) ∘ z)).comp (map u) := by ext a <;> simp
    rw [← RingHom.comp_apply,← H,RingHom.comp_apply]
    exact (hQu.map u).ne_zero

end
end ConjectureE.CoverDescent
