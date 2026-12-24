import ConjectureE.CoverDescent.GenericPointDomain
import ConjectureE.CoverDescent.BoundedFactors

/-! # A common irreducible factor at pairs of points in general fibres -/

open MvPolynomial
namespace ConjectureE.CoverDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
variable {K E : Type} [Field K] [Field E]
variable {ι σ : Type} [Fintype σ]

omit [Fintype σ] in
theorem generic_exclusion [IsDomain R] [IsDomain A] [Algebra R K] [IsFractionRing R K]
    (i : R →+* A) (hi : i.Smooth) (o : A →+* K) (ho : o.comp i = algebraMap R K)
    (F : MvPolynomial σ R) (z : σ → A) (hz : eval₂Hom i z F = 0)
    (j : R →+* E) (hj : Function.Injective j) : ¬ SeparatedFactors i F z j := by
  obtain ⟨D,_,_,u,e,h,ev⟩ := common_domain i hi o ho j hj
  rintro ⟨x,y,P,Q,hx,hy,hf,hp,hq⟩
  have H := congrArg u hz
  rw [map_evaluation,h,← eval₂Hom_map_hom,hf,map_mul,map_zero] at H
  rcases mul_eq_zero.mp H with H|H
  · obtain ⟨v,hv,he⟩ := ev x hx
    have H' := congrArg v H
    rw [map_evaluation,he,map_zero] at H'
    have hcomp : v ∘ u ∘ z = x ∘ z := by rw [← hv]; rfl
    rw [hcomp] at H'
    exact hp H'
  · obtain ⟨v,hv,he⟩ := ev y hy
    have H' := congrArg v H
    rw [map_evaluation,he,map_zero] at H'
    have hcomp : v ∘ u ∘ z = y ∘ z := by rw [← hv]; rfl
    rw [hcomp] at H'
    exact hq H'

theorem general_exclusion [IsDomain R] [IsDomain A] [Algebra R K] [IsFractionRing R K]
    (i : R →+* A) (hi : i.Smooth) (o : A →+* K) (ho : o.comp i = algebraMap R K)
    (F : MvPolynomial σ R) (z : σ → A) (hz : eval₂Hom i z F = 0)
    (k : Type) [Field k] :
    ∃ c : R, c ≠ 0 ∧ ∀ r : R →+* k, r c ≠ 0 → ¬ SeparatedFactors i F z r := by
  classical
  by_contra! h
  choose r hr hb using (fun a : {x : R // x ≠ 0} => h a.val a.property)
  have inj : Function.Injective (Pi.ringHom r) := by
    intro x y he
    by_contra hne
    let a : {x : R // x ≠ 0} := ⟨x - y,sub_ne_zero.mpr hne⟩
    apply hr a
    change r a (x - y) = 0
    rw [map_sub,sub_eq_zero]
    exact congrFun he a
  obtain ⟨E,_,j,hj,bad⟩ := pack_bad i F z r inj hb
  exact generic_exclusion i hi o ho F z hz j hj bad

omit [Fintype σ] in
theorem split_factors (x y : σ → K) (f : MvPolynomial σ K) (hf : f ≠ 0)
    (h : ∀ p : MvPolynomial σ K, Prime p → p ∣ f → eval x p ≠ 0 ∨ eval y p ≠ 0) :
    ∃ P Q, f = P * Q ∧ eval x P ≠ 0 ∧ eval y Q ≠ 0 := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ f hu => exact ⟨f,1,(mul_one _).symm,(hu.map _).ne_zero,(isUnit_one.map _).ne_zero⟩
  | h₃ a p ha hp ih =>
    obtain ⟨P,Q,he,hP,hQ⟩ := ih ha fun q hq hqa => h q hq (dvd_mul_of_dvd_right hqa _)
    rcases h p hp (dvd_mul_right ..) with h₁|h₂
    · exact ⟨p * P,Q,by rw [he,mul_assoc],by rw [map_mul]; exact mul_ne_zero h₁ hP,hQ⟩
    · exact ⟨P,p * Q,by rw [he,mul_left_comm],hP,by rw [map_mul]; exact mul_ne_zero h₂ hQ⟩

omit [Fintype σ] in
theorem common_prime (i : R →+* A) (F : MvPolynomial σ R) (z : σ → A)
    (r : R →+* K) (hn : map r F ≠ 0) (h : ¬ SeparatedFactors i F z r)
    (x y : A →+* K) (hx : x.comp i = r) (hy : y.comp i = r) :
    ∃ H, Prime H ∧ H ∣ map r F ∧ eval (x ∘ z) H = 0 ∧ eval (y ∘ z) H = 0 := by
  by_contra! bad
  obtain ⟨P,Q,hf,hp,hq⟩ := split_factors (x ∘ z) (y ∘ z) _ hn
    fun p h₁ h₂ => or_iff_not_imp_left.mpr fun h₃ => bad p h₁ h₂ (not_not.mp h₃)
  exact h ⟨x,y,P,Q,hx,hy,hf,hp,hq⟩

end
end ConjectureE.CoverDescent
