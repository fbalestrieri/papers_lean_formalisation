import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.RingHom.Etale

/-! # Étale neighbourhoods obtained from systems with invertible linear part -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R S F I : Type} [CommRing R] [CommRing S] [Field F] [Fintype I] [DecidableEq I]

abbrev origin (a : R →+* F) := eval₂Hom a (0 : I → F)
abbrev first (a : R →+* F) (v : I → F) :=
  eval₂Hom ((inlHom F F).comp a) (fun i => inr (v i))

omit [Fintype I] [DecidableEq I] in
theorem first_fst (a : R →+* F) (v : I → F) (g : MvPolynomial I R) :
    (first a v g).fst = origin a g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [first,origin]
  | add p q hp hq => simp only [map_add,fst_add,hp,hq]
  | mul_X p i hp => simp [first,origin]

theorem first_snd (a : R →+* F) (v : I → F) (g : MvPolynomial I R) :
    (first a v g).snd = ∑ i, v i * origin a (pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [first]
  | add p q hp hq => simp only [map_add,snd_add,hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hx : first a v (X j) = inr (v j) := by simp [first]
    have he : origin a (X j : MvPolynomial I R) = 0 := by simp [origin]
    rw [map_mul,snd_mul,hx,first_fst]
    simp only [pderiv_mul,map_add,map_mul,he,mul_zero,zero_add,pderiv_X,
      Pi.single_apply,apply_ite (origin a),map_zero,mul_ite,mul_one]
    rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
    simp [mul_comm]

theorem det_ne_zero (a : R →+* F) (g : I → MvPolynomial I R)
    (hg : ∀ i, origin a (g i) = 0)
    (ht : ∀ v : I → F, (∀ i, first a v (g i) = 0) → v = 0) :
    (origin a) (Matrix.det (Matrix.of fun i j => pderiv i (g j))) ≠ 0 := by
  rw [RingHom.map_det]
  intro he
  obtain ⟨v,hv,eq⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr he
  apply hv
  apply ht
  intro i
  apply TrivSqZeroExt.ext
  · rw [first_fst,hg]; rfl
  rw [first_snd]
  exact congrFun eq i

variable [Algebra R S]

omit [Fintype I] [DecidableEq I] in
theorem away_etale [Finite I] (P : Algebra.PreSubmersivePresentation R S I I) :
    Algebra.Etale R (Localization.Away P.jacobian) := by
  let T := Localization.Away P.jacobian
  let Q := Algebra.PreSubmersivePresentation.localizationAway T P.jacobian
  have he : IsUnit (Q.comp P).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.smul_def,Algebra.PreSubmersivePresentation.localizationAway_jacobian]
    exact (IsLocalization.Away.algebraMap_isUnit _).mul
      (IsLocalization.Away.algebraMap_isUnit _)
  let A : Algebra.SubmersivePresentation R T (Unit ⊕ I) (Unit ⊕ I) := ⟨Q.comp P,he⟩
  haveI := A.isStandardSmoothOfRelativeDimension (n := 0) (Nat.sub_self _)
  infer_instance

/-- Localize the presentation at its Jacobian while preserving a
specified ring-valued solution where the Jacobian is invertible. -/
theorem solve_of_unit {O : Type} [CommRing O] (o : MvPolynomial I R →+* O)
    (g : I → MvPolynomial I R) (hg : ∀ i, o (g i) = 0)
    (hu : IsUnit (o (Matrix.det (Matrix.of fun i j => pderiv i (g j))))) :
    ∃ (B : Type) (_ : CommRing B) (s : MvPolynomial I R →+* B) (e : B →+* O),
      (s.comp C).Etale ∧ e.comp s = o ∧ ∀ i, s (g i) = 0 := by
  let J := Ideal.span (Set.range g)
  let A := MvPolynomial I R ⧸ J
  let m := Ideal.Quotient.mk J
  let P : Algebra.PreSubmersivePresentation R A I I :=
    ⟨Algebra.Presentation.naive (v := g),id,Function.injective_id⟩
  let b := Ideal.Quotient.lift J (o) (by
    change J ≤ RingHom.ker (o)
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hg i)
  have he : b.comp m = o := rfl
  have hj : IsUnit (b P.jacobian) := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have eq : P.jacobiMatrix = Matrix.of fun i j => pderiv i (g j) := by
      ext i j : 1
      rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
      rfl
    rw [eq]
    exact hu
  let B := Localization.Away P.jacobian
  let e : B →+* O := IsLocalization.Away.lift P.jacobian hj
  let s := (algebraMap A B).comp m
  refine ⟨B,inferInstance,s,e,?_,?_,?_⟩
  · have eq : s.comp C = algebraMap R B := by rw [IsScalarTower.algebraMap_eq R A B]; rfl
    rw [eq]
    exact RingHom.etale_algebraMap.mpr (away_etale P)
  · apply RingHom.ext
    intro q
    exact (IsLocalization.Away.lift_eq _ hj (m q)).trans (DFunLike.congr_fun he q)
  intro i
  have hh : m (g i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_range_self i))
  rw [show s = _ from rfl,RingHom.comp_apply,hh,map_zero]

end
end ConjectureE.Implicit
