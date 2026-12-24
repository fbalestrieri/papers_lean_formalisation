import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Filtration

/-! # Finite generation after completion along one equation

Lift finitely many generators modulo the equation and iterate. Their
coefficients form power series. Krull intersection proves the expansion
in any Noetherian domain in which the equation is a nonunit.
-/

open PowerSeries
namespace ConjectureE.ConnectedSections
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {S R B : Type} [CommRing S] [CommRing R] [CommRing B]
    (h : S →+* R) (f : R) (η : R →+* B) (ρ : S⟦X⟧ →+* B)

omit [CommRing R] in
theorem series_recursion (c : R → S) (r : R → R) (a : R) :
    (PowerSeries.mk fun n => c ((r^[n]) a)) =
      X * (PowerSeries.mk fun n => c ((r^[n]) (r a))) + C (c a) := by
  conv_lhs => rw [eq_X_mul_shift_add_const (PowerSeries.mk fun n => c ((r^[n]) a))]
  simp only [coeff_mk,constantCoeff_mk,Function.iterate_succ_apply,
    Function.iterate_zero_apply]

omit [CommRing R] in
theorem unique_recursion [IsDomain B] [IsNoetherianRing B]
    {t : B} (ht : ¬IsUnit t) (u v : R → B) (r : R → R)
    (e : ∀ a, u a - v a = t * (u (r a) - v (r a))) : ∀ a, u a = v a := by
  have H (n : ℕ) (a : R) : t ^ n ∣ u a - v a := by
    induction n generalizing a with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      rw [e a,pow_succ']
      exact mul_dvd_mul_left t (ih (r a))
  have ne := mt Ideal.span_singleton_eq_top.mp ht
  intro a
  rw [← sub_eq_zero,← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isDomain _ ne]
  refine (Submodule.mem_iInf _).mpr fun n => ?_
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact H n a

theorem series_expansion [IsDomain B] [IsNoetherianRing B]
    (hc : ∀ z, ρ (C z) = η (h z)) (hx : ρ X = η f) (hn : ¬ IsUnit (η f))
    {m : ℕ} (v : Fin m → R)
    (gen : ∀ a : R, ∃ (c : Fin m → S) (b : R), a = f * b + ∑ i, h (c i) * v i) :
    ∀ a : R, ∃ w : Fin m → S⟦X⟧, η a = ∑ i, ρ (w i) * η (v i) := by
  choose c r eq using gen
  let w (a : R) (i : Fin m) : S⟦X⟧ := PowerSeries.mk fun n => c ((r^[n]) a) i
  let u (a : R) := ∑ i, ρ (w a i) * η (v i)
  have e (a : R) : u a = η f * u (r a) + ∑ i, η (h (c a i)) * η (v i) := by
    unfold u
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have H : w a i = X * w (r a) i + C (c a i) :=
      series_recursion (fun z => c z i) r a
    rw [H,map_add,map_mul,hx,hc,add_mul,mul_assoc]
  have E (a : R) : η a - u a = η f * (η (r a) - u (r a)) := by
    have H := congrArg η (eq a)
    simp only [map_add,map_mul,map_sum] at H
    rw [e a,H]
    ring
  exact fun a => ⟨w a,unique_recursion hn η u r E a⟩

theorem series_injective [IsDomain B]
    (hc : ∀ z, ρ (C z) = η (h z)) (hx : ρ X = η f) (hn : η f ≠ 0)
    (indep : ∀ z, η f ∣ η (h z) → z = 0) : Function.Injective ρ := by
  apply (injective_iff_map_eq_zero _).mpr
  intro g hg
  have step (u : S⟦X⟧) (hu : ρ u = 0) :
      u.constantCoeff = 0 ∧ ρ (PowerSeries.mk fun n => coeff (n+1) u) = 0 := by
    let v := PowerSeries.mk fun n => coeff (n+1) u
    have H : 0 = η f * ρ v + η (h u.constantCoeff) := by
      have hh := congrArg ρ (eq_X_mul_shift_add_const u)
      rw [hu,map_add,map_mul,hx,hc] at hh
      exact hh
    have h0 := indep u.constantCoeff ⟨-ρ v,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right H.symm⟩
    rw [h0,map_zero,map_zero,add_zero] at H
    exact ⟨h0,(mul_eq_zero.mp H.symm).resolve_left hn⟩
  ext i
  rw [map_zero]
  induction i generalizing g with
  | zero => rw [coeff_zero_eq_constantCoeff]; exact (step _ hg).1
  | succ n ih => simpa only [coeff_mk] using ih _ (step _ hg).2

theorem generators_mod (fin : ((Ideal.Quotient.mk (Ideal.span {f})).comp h).Finite) :
    ∃ (m : ℕ) (v : Fin m → R), ∀ a : R, ∃ (c : Fin m → S) (b : R),
      a = f * b + ∑ i, h (c i) * v i := by
  let I := Ideal.span {f}
  let q := Ideal.Quotient.mk I
  letI := (q.comp h).toAlgebra
  haveI : Module.Finite S (R ⧸ I) := RingHom.finite_algebraMap.mp fin
  obtain ⟨m,w,hw⟩ := Module.Finite.exists_fin (R := S) (M := R ⧸ I)
  choose v hv using fun i => Ideal.Quotient.mk_surjective (w i)
  refine ⟨m,v,fun a => ?_⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp
    (show q a ∈ Submodule.span S (Set.range w) by rw [hw]; trivial)
  have he : a - ∑ i, h (c i) * v i ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_sum,sub_eq_zero]
    refine hc.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Algebra.smul_def,map_mul,hv]
    rfl
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp he
  exact ⟨c,b,sub_eq_iff_eq_add.mp hb⟩

theorem finite_series [IsDomain B] [IsNoetherianRing B]
    (hc : ∀ z, ρ (C z) = η (h z)) (hx : ρ X = η f) (hn : ¬ IsUnit (η f))
    (fin : ((Ideal.Quotient.mk (Ideal.span {f})).comp h).Finite) :
    letI := ρ.toAlgebra
    Module.Finite S⟦X⟧ (Algebra.adjoin S⟦X⟧ (Set.range η)) := by
  letI := ρ.toAlgebra
  obtain ⟨m,v,gen⟩ := generators_mod h f fin
  have eq : (Algebra.adjoin S⟦X⟧ (Set.range η)).toSubmodule =
      Submodule.span S⟦X⟧ (Set.range (η ∘ v)) := by
    rw [Algebra.adjoin_eq_span]
    apply le_antisymm
    · have hcl : Submonoid.closure (Set.range η) ≤ η.range.toSubmonoid :=
        Submonoid.closure_le.mpr (fun _ hz => hz)
      apply Submodule.span_le.mpr
      intro z hz
      obtain ⟨a,rfl⟩ := hcl hz
      obtain ⟨w,hw⟩ := series_expansion h f η ρ hc hx hn v gen a
      rw [hw]
      exact Submodule.sum_mem _ (fun i _ =>
        Submodule.smul_mem _ (w i) (Submodule.subset_span (Set.mem_range_self i)))
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact Submonoid.subset_closure ⟨v i,rfl⟩
  change Module.Finite S⟦X⟧ (Algebra.adjoin S⟦X⟧ (Set.range η)).toSubmodule
  rw [Module.Finite.iff_fg,eq]
  exact Submodule.fg_span (Set.finite_range _)

end
end ConjectureE.ConnectedSections
