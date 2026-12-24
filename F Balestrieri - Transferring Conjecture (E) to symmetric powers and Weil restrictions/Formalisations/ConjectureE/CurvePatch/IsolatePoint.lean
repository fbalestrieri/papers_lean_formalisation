import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.DedekindDomain.Basic

/-! # Isolating a point on an affine étale curve -/

open scoped nonZeroDivisors
namespace ConjectureE.CurvePatch
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R A : Type} [CommRing R] [CommRing A]

theorem dimension (R A : Type) [CommRing R] [CommRing A] [IsDomain A]
    [Ring.DimensionLEOne R] [Algebra R A] [Algebra.QuasiFinite R A] :
    Ring.DimensionLEOne A where
  maximalOfPrime := by
    intro P hP hp
    obtain ⟨Q,hQ,h⟩ := Ideal.exists_le_maximal P hp.ne_top
    have hu : P.under R ≠ ⊥ := by
      intro e
      exact hP (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) ⊥ P bot_le
        (le_antisymm (Ideal.comap_mono bot_le) (by rw [e]; exact bot_le))).symm
    have hm := (inferInstance : (P.under R).IsPrime).isMaximal hu
    have he := hm.eq_of_le (inferInstance : (Q.under R).IsPrime).ne_top (Ideal.comap_mono h)
    exact (Algebra.QuasiFinite.eq_of_le_of_under_eq P Q h he).symm ▸ hQ

variable [Ring.DimensionLEOne A] [IsNoetherianRing A]

theorem few_primes {x : A} (hx : x ≠ 0) :
    {P : Ideal A | P.IsPrime ∧ x ∈ P}.Finite := by
  apply (Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {x})).subset
  rintro P ⟨hp,h⟩
  refine ⟨⟨hp,(Ideal.span_singleton_le_iff_mem _).mpr h⟩,?_⟩
  intro Q hQ he
  have hn : Q ≠ ⊥ := by
    have hm := (Ideal.span_singleton_le_iff_mem Q).mp hQ.2
    exact fun e => hx (by rwa [e,Ideal.mem_bot] at hm)
  exact ((hQ.1.isMaximal hn).eq_of_le hp.ne_top he).ge

theorem isolate (q : Ideal A) [q.IsPrime] {x : A} (hx : x ≠ 0) :
    ∃ b : A, b ∉ q ∧ ∀ P : Ideal A, P.IsPrime → x ∈ P → b ∉ P → P = q := by
  classical
  let S := {P : Ideal A | P.IsPrime ∧ x ∈ P} \ {q}
  haveI : Fintype S := (show S.Finite from (few_primes hx).diff).fintype
  have point (P : S) : ∃ t : A, t ∈ P.val ∧ t ∉ q := by
    have h := P.property
    have ne : P.val ≠ ⊥ := by
      intro he
      apply hx
      have hm := h.1.2
      rwa [he,Ideal.mem_bot] at hm
    by_contra! h'
    exact h.2 ((h.1.1.isMaximal ne).eq_of_le (inferInstance : q.IsPrime).ne_top h')
  choose b hb hq using point
  refine ⟨∏ p, b p,?_,fun P hp h h' => ?_⟩
  · intro hn
    obtain ⟨i,_,hi⟩ := (inferInstance : q.IsPrime).prod_mem_iff.mp hn
    exact hq i hi
  by_contra ne
  let i : S := ⟨P,⟨hp,h⟩,ne⟩
  exact h' (P.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (hb i))

variable [IsDomain A]

/-- Around a rational point over a zero of x we can both isolate the
fibre point and make any prescribed nonzero function on the punctured
neighbourhood invertible there, after shrinking the neighbourhood. -/
theorem isolate_and_invert {K : Type} [Field K] (β : A →+* K)
    {x : A} (hx : x ≠ 0) (hβ : β x = 0) {z : Localization.Away x} (hz : z ≠ 0) :
    ∃ (b : A) (γ : Localization.Away b →+* K),
      (∀ a, γ (algebraMap A _ a) = β a) ∧
      (∀ P : Ideal (Localization.Away b), P.IsPrime →
        algebraMap A _ x ∈ P → P = RingHom.ker γ) ∧
      ∀ (T : Type) [CommRing T] (f : Localization.Away b →+* T)
        (g : Localization.Away x →+* T),
        f.comp (algebraMap A _) = g.comp (algebraMap A _) → IsUnit (g z) := by
  obtain ⟨n,y,hy⟩ := IsLocalization.Away.surj x z
  have hn : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact hz (((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x) x).pow n).mul_right_cancel
      (hy.trans (zero_mul _).symm))
  let q := RingHom.ker β
  haveI : q.IsPrime := RingHom.ker_isPrime β
  obtain ⟨b,hb,h⟩ := isolate q (mul_ne_zero hx hn)
  have hu : IsUnit (β b) := isUnit_iff_ne_zero.mpr hb
  let γ : Localization.Away b →+* K := IsLocalization.Away.lift b hu
  have hγ (a : A) : γ (algebraMap A _ a) = β a := IsLocalization.Away.lift_eq _ hu a
  refine ⟨b,γ,hγ,?_,?_⟩
  · intro P hp hm
    apply (IsLocalization.orderEmbedding (Submonoid.powers b) (Localization.Away b)).injective
    have e : P.under A = q :=
      h _ inferInstance (Ideal.mul_mem_right _ _ (show x ∈ P.under A from hm))
        (P.notMem_of_isUnit (IsLocalization.Away.algebraMap_isUnit b))
    refine e.trans ?_
    change q = (RingHom.ker γ).under A
    ext a
    change β a = 0 ↔ γ (algebraMap A _ a) = 0
    rw [hγ]
  intro T _ f g e
  apply isUnit_of_dvd_unit (dvd_mul_right (g z) (g ((algebraMap A _ x)^n)))
  rw [← map_mul,hy,← show f (algebraMap A _ y) = g (algebraMap A _ y) from DFunLike.congr_fun e y]
  by_contra bad
  obtain ⟨P,hP,hmem⟩ := Ideal.exists_le_maximal _
    (mt Ideal.span_singleton_eq_top.mp bad)
  let Q := P.comap (f.comp (algebraMap A _))
  have ey : y ∈ Q := hmem (Ideal.subset_span (by simp))
  have eb : b ∉ Q := P.notMem_of_isUnit ((IsLocalization.Away.algebraMap_isUnit b).map f)
  have eq := h Q inferInstance (Q.mul_mem_left _ ey) eb
  have ex : x ∈ Q := by
    rw [eq]
    exact hβ
  exact P.notMem_of_isUnit ((IsLocalization.Away.algebraMap_isUnit x).map g)
    ((show f (algebraMap A _ x) = g (algebraMap A _ x) from DFunLike.congr_fun e x) ▸
      (show f (algebraMap A _ x) ∈ P from ex))

section

variable {B E : Type} [CommRing B] [CommRing E] [IsDomain E]
    [Algebra R B] [Algebra R E] [Algebra.EssFiniteType R B] [Algebra.FormallyUnramified R B]

open scoped TensorProduct

/-- Two lifts to a separated unramified affine chart agree on a domain
if they agree at one prime. -/
theorem equal_on_domain (x y : B →ₐ[R] E) (P : Ideal E) [P.IsPrime]
    (h : ∀ b, x b - y b ∈ P) : x = y := by
  obtain ⟨t,ht,prod⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.mp
    (inferInstance : Algebra.FormallyUnramified R B)
  let f := Ideal.Quotient.mkₐ R P
  let j := Algebra.TensorProduct.productMap x y
  have H (a : B ⊗[R] B) :
      f (j a) = f (x (Algebra.TensorProduct.lmul' R a)) := by
    induction a with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b =>
      have e : f (x b) = f (y b) := Ideal.Quotient.eq.mpr (h b)
      simp [j,e]
  have ne : j t ≠ 0 := by
    intro he
    have e := H t
    rw [he,prod,map_zero,map_one,map_one] at e
    exact zero_ne_one e
  ext a
  have he := congrArg j (ht a)
  rw [map_mul,map_zero] at he
  have eq := (mul_eq_zero.mp he).resolve_right ne
  symm
  simpa [j,sub_eq_zero] using eq

end

end
end ConjectureE.CurvePatch
