import ConjectureE.Hensel.HenselEtale

/-! # Coefficient fields in equicharacteristic Henselian rings -/

open Polynomial
open scoped nonZeroDivisors
namespace ConjectureE.Hensel
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R F k K : Type} [CommRing R] [Field F] [Field k] [Field K]
    (π : R →+* F) (hp : Function.Surjective π)

section
variable [HenselianLocalRing R] [CharZero F] [Algebra K R] [Algebra K F]
    (e : π.comp (algebraMap K R) = algebraMap K F)

include hp e in
theorem lift_polynomials (x : F) :
    ∃ y : R, π y = x ∧ ∀ p : K[X], aeval x p = 0 → aeval y p = 0 := by
  by_cases hi : IsAlgebraic K x
  · haveI : CharZero K := ⟨fun m n h => Nat.cast_injective (R := F) (by
      simpa only [map_natCast] using congrArg (algebraMap K F) h)⟩
    let f := minpoly K x
    have hm : f.Monic := minpoly.monic hi.isIntegral
    have hx : aeval x f = 0 := minpoly.aeval _ _
    have hd := (minpoly.irreducible hi.isIntegral).separable.aeval_derivative_ne_zero hx
    have he : (f.map (algebraMap K R)).eval₂ π x = 0 := by
      rw [eval₂_map,e]
      exact hx
    have he' : (f.map (algebraMap K R)).derivative.eval₂ π x ≠ 0 := by
      rw [derivative_map,eval₂_map,e]
      exact hd
    have step := (HenselianLocalRing.TFAE R).out 0 2
    obtain ⟨y,hy,ey⟩ := step.mp inferInstance π hp _ (hm.map _) x he he'
    refine ⟨y,ey,?_⟩
    intro p hp
    obtain ⟨q,rfl⟩ := minpoly.dvd K x hp
    have hy' : aeval y f = 0 := by rw [aeval_def,← eval_map]; exact hy
    rw [map_mul,show aeval y (minpoly K x) = 0 from hy',zero_mul]
  obtain ⟨y,hy⟩ := hp x
  refine ⟨y,hy,?_⟩
  intro p h
  have he : p = 0 := by_contra fun hp => hi ⟨_,hp,h⟩
  rw [he,map_zero]

omit [HenselianLocalRing R] [CharZero F] in
include e in
theorem injective_on_polynomials {x : F} {y : R} (hy : π y = x)
    (h : ∀ p : K[X], aeval x p = 0 → aeval y p = 0) :
    Set.InjOn π ((aeval y : K[X] →ₐ[K] R).toRingHom.range : Set R) := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ he
  change π (aeval y p) = π (aeval y q) at he
  have eq (g : K[X]) : π (aeval y g) = aeval x g := by
    rw [aeval_def,← eval_map,← eval₂_at_apply,eval₂_map,e,hy]
    rfl
  rw [eq,eq] at he
  have H := h (p-q) (by rw [map_sub,he,sub_self])
  rw [map_sub,sub_eq_zero] at H
  exact H

end

theorem maximal_subring (b : k →+* R) :
    ∃ D : Subring R, b.range ≤ D ∧ Maximal (fun C : Subring R => Set.InjOn π (C : Set R)) D := by
  apply zorn_le_nonempty₀ {C : Subring R | Set.InjOn π (C : Set R)}
  · intro c hc chain C hC
    refine ⟨sSup c,?_,fun _ h => le_sSup h⟩
    intro x hx y hy he
    obtain ⟨A,hA,hx⟩ := (Subring.mem_sSup_of_directedOn ⟨C,hC⟩ chain.directedOn).mp hx
    obtain ⟨B,hB,hy⟩ := (Subring.mem_sSup_of_directedOn ⟨C,hC⟩ chain.directedOn).mp hy
    obtain ⟨T,hT,i,j⟩ := chain.directedOn A hA B hB
    exact (show Set.InjOn π (T : Set R) from hc hT) (i hx) (j hy) he
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
  exact congrArg b ((π.comp b).injective e)

include hp in
theorem field_map [IsLocalRing R] (D : Subring R) (h : Set.InjOn π (D : Set R)) :
    ∃ (K : Type) (_ : Field K) (j : K →+* R), D ≤ j.range := by
  have hf : Function.Injective (π.comp D.subtype) := fun x y e =>
    Subtype.ext (h x.property y.property e)
  haveI : IsDomain D := hf.isDomain _
  let K := FractionRing D
  have hu (w : nonZeroDivisors D) : IsUnit (D.subtype w) := by
    by_contra hn
    have H : D.subtype w ∈ IsLocalRing.maximalIdeal R := hn
    rw [← IsLocalRing.ker_eq_maximalIdeal π hp,RingHom.mem_ker] at H
    exact nonZeroDivisors.ne_zero w.property (hf (H.trans (map_zero _).symm))
  let j : K →+* R := IsLocalization.lift hu
  refine ⟨K,inferInstance,j,fun a ha => ⟨algebraMap D K ⟨a,ha⟩,?_⟩⟩
  exact IsLocalization.lift_eq hu ⟨a,ha⟩

include hp in
/-- A residue map in equicharacteristic zero admits a section extending
any given coefficient subfield. -/
theorem coefficient_field [HenselianLocalRing R] [CharZero F] (b : k →+* R) :
    ∃ j : F →+* R, π.comp j = RingHom.id _ ∧ j.comp (π.comp b) = b := by
  obtain ⟨D,hb,hD⟩ := maximal_subring π b
  obtain ⟨K,_,a,ha⟩ := field_map π hp D hD.1
  letI : Algebra K R := a.toAlgebra
  letI : Algebra K F := (π.comp a).toAlgebra
  let f := π.comp D.subtype
  have hf : Function.Injective f := fun x y e => Subtype.ext (hD.1 x.property y.property e)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y,hy,h⟩ := lift_polynomials (K := K) π hp rfl x
    let C := (aeval y : K[X] →ₐ[K] R).toRingHom.range
    have hc : D ≤ C := by
      apply ha.trans
      rintro _ ⟨c,rfl⟩
      exact ⟨Polynomial.C c,aeval_C _ _⟩
    have le : C ≤ D := hD.2 (injective_on_polynomials π (K := K) rfl hy h) hc
    exact ⟨⟨y,le ⟨X,aeval_X _⟩⟩,hy⟩
  let e := RingEquiv.ofBijective f ⟨hf,hs⟩
  let j := D.subtype.comp e.symm.toRingHom
  refine ⟨j,RingHom.ext (fun x => e.apply_symm_apply x),RingHom.ext fun c => ?_⟩
  exact congrArg D.subtype (e.symm_apply_apply ⟨b c,hb ⟨c,rfl⟩⟩)

end
end ConjectureE.Hensel
