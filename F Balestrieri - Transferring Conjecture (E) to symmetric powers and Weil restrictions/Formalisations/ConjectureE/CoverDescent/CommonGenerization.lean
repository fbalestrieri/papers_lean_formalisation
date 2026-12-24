import ConjectureE.CoverDescent.HypersurfaceChart
import ConjectureE.CoverDescent.GeneralFactors

/-! # A common generization in a smooth fibre -/

open MvPolynomial
namespace ConjectureE.CoverDescent.Chart
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
variable {K E : Type} [Field K] [Field E]
variable {σ : Type}
variable {i : R →+* A} (D : Chart σ i)

theorem evaluation : eval₂Hom i (D.φ ∘ X) = D.φ := by
  ext x
  · rw [RingHom.comp_apply,eval₂Hom_C]
    exact (DFunLike.congr_fun D.base x).symm
  · simp

theorem point_map (r : R →+* K) (x : A →+* K) (hx : x.comp i = r) (w : MvPolynomial σ R) :
    eval (x ∘ D.φ ∘ X) (map r w) = x (D.φ w) := by
  conv_rhs => rw [← D.evaluation,map_evaluation,hx]
  exact eval_map _ _ _

theorem factor_specializes (r : R →+* K) (x : A →+* K) (hx : x.comp i = r)
    (H : MvPolynomial σ K) (h : eval (x ∘ D.φ ∘ X) H = 0)
    (w : MvPolynomial σ R) (hw : H ∣ map r w) : x (D.φ w) = 0 := by
  rw [← D.point_map r x hx]
  have e := map_dvd (eval (x ∘ D.φ ∘ X)) hw
  rwa [h,zero_dvd_iff] at e

theorem prime_field (H : MvPolynomial σ K) (h : Prime H) :
    ∃ (E : Type) (_ : Field E) (u : MvPolynomial σ K →+* E),
      ∀ p, u p = 0 ↔ H ∣ p := by
  let I := Ideal.span {H}
  haveI : I.IsPrime := (Ideal.span_singleton_prime h.ne_zero).mpr h
  let B := MvPolynomial σ K ⧸ I
  let E := FractionRing B
  refine ⟨E,inferInstance,(algebraMap B E).comp (Ideal.Quotient.mk I),fun p => ?_⟩
  rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective B E),
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton

theorem generalizes (r : R →+* K) (x : A →+* K) (hx : x.comp i = r)
    (H : MvPolynomial σ K) (h : eval (x ∘ D.φ ∘ X) H = 0)
    (u : MvPolynomial σ K →+* E) (hu : ∀ p, u p = 0 ↔ H ∣ p)
    (q : A →+* E) (hq : q.comp D.φ = u.comp (map r)) : RingHom.ker q ≤ RingHom.ker x := by
  intro a ha
  obtain ⟨w,m,hw⟩ := D.clear a
  have he : u (map r w) = 0 := by
    rw [← RingHom.comp_apply,← hq,RingHom.comp_apply,← hw,map_mul,RingHom.mem_ker.mp ha,zero_mul]
  have hm := D.factor_specializes r x hx H h w ((hu _).mp he)
  rw [← hw,map_mul] at hm
  exact ((D.unit.pow m).map x).mul_left_eq_zero.mp hm

/-- In a general fibre, any two rational points have a common
generization which is still in the same fibre. -/
theorem fibre_point [IsDomain R] [IsDomain A] [Fintype σ] [Algebra R K] [IsFractionRing R K]
    (D : Chart σ i) (hi : i.Smooth) (o : A →+* K) (ho : o.comp i = algebraMap R K)
    (k : Type) [Field k] :
    ∃ c : R, c ≠ 0 ∧ ∀ (r : R →+* k), r c ≠ 0 → ∀ (x y : A →+* k), x.comp i = r →
      y.comp i = r → ∃ (E : Type) (_ : Field E) (q : A →+* E),
        RingHom.ker (q.comp i) = RingHom.ker r ∧
        RingHom.ker q ≤ RingHom.ker x ∧ RingHom.ker q ≤ RingHom.ker y := by
  obtain ⟨c,hc,h⟩ := general_exclusion i hi o ho D.F (D.φ ∘ X)
    (by rw [D.evaluation,D.rel]) k
  obtain ⟨m,hm⟩ := exists_coeff_ne_zero D.nonzero
  refine ⟨c * coeff m D.F,mul_ne_zero hc hm,fun r hrc x y hx hy => ?_⟩
  rw [map_mul] at hrc
  have hn : map r D.F ≠ 0 := by
    intro he
    apply right_ne_zero_of_mul hrc
    rw [← coeff_map,he,coeff_zero]
  obtain ⟨H,hp,hd,h₁,h₂⟩ := common_prime _ _ _ _ hn (h r (left_ne_zero_of_mul hrc)) x y hx hy
  obtain ⟨E,_,u,hu⟩ := prime_field H hp
  have hg : u (map r D.G) ≠ 0 :=
    fun e => (D.unit.map x).ne_zero (D.factor_specializes r x hx H h₁ _ ((hu _).mp e))
  obtain ⟨q,hq⟩ := D.lift E (u.comp (map r)) ((hu _).mpr hd) hg
  refine ⟨E,inferInstance,q,?_,D.generalizes r x hx H h₁ u hu q hq,
    D.generalizes r y hy H h₂ u hu q hq⟩
  have eq : q.comp i = (u.comp C).comp r := by
    rw [← D.base,← RingHom.comp_assoc,hq]
    ext a
    simp
  rw [eq]
  ext a
  rw [RingHom.mem_ker,RingHom.mem_ker,RingHom.comp_apply,
    map_eq_zero_iff _ (u.comp (C (σ := σ))).injective]

end
end ConjectureE.CoverDescent.Chart
