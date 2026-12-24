import ConjectureE.SheafLift.UnitDatum

/-! # Vanishing of the first obstruction on a PID or on a dense open -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal LineDescent
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.Etale R A] [Algebra.Etale R B] [Algebra.Etale A B]
    {z : Sec (nextObj (gm R)) (test R A)} {x : Sec (mid (gm R)) (test R B)}
    {d : (B ⊗[A] B)ˣ}

theorem Datum.descend (h : Datum A x d)
    (hx : atTest (proj (gm R)) _ x = res _ (arrow (incl R A B)) z)
    {S D : Type} [CommRing S] [CommRing D] [Algebra R S] [Algebra R D]
    [Algebra.Etale R S] [Algebra.Etale R D]
    (p : A →ₐ[R] S) (f : B →ₐ[R] D) (q : S →ₐ[R] D)
    (e : f.comp (incl R A B) = q.comp p)
    (hs : Function.Surjective (PrimeSpectrum.comap q.toRingHom))
    {b : B} (hb : right A B b = left A B b * d.val) (hu : IsUnit (f b)) :
    ∃ y : Sec (mid (gm R)) (test R S), atTest (proj (gm R)) _ y = res _ (arrow p) z := by
  let y := res (mid (gm R)) (arrow f) x - insertUnit R D hu.unit
  have he (E : Type) [CommRing E] [Algebra R E] [Algebra.Etale R E]
      (l m : D →ₐ[R] E) (hl : l.comp q = m.comp q) :
      res (mid (gm R)) (arrow l) y = res (mid (gm R)) (arrow m) y := by
    have hh := h.pair (m.comp f) (l.comp f)
      (by rw [AlgHom.comp_assoc,AlgHom.comp_assoc,e,← AlgHom.comp_assoc,
        ← AlgHom.comp_assoc,hl]) hb (unitMap m hu.unit) (unitMap l hu.unit) rfl rfl
    dsimp only [y]
    rw [map_sub,map_sub,res_insertUnit,res_insertUnit,res_comp,res_comp,arrow_comp,arrow_comp]
    exact sub_eq_sub_iff_sub_eq_sub.mpr hh
  obtain ⟨t,ht⟩ := descend_affine q hs y he
  haveI : Surjective (arrow q).left := ⟨hs⟩
  refine ⟨t,res_injective _ (arrow q) ?_⟩
  rw [← natural,ht,show y = _ - _ from rfl,map_sub,insertUnit,proj_zero,sub_zero,
    natural,hx,res_comp,res_comp,arrow_comp,arrow_comp,e]

theorem Datum.after_base_change (h : Datum A x d)
    (hx : atTest (proj (gm R)) _ x = res _ (arrow (incl R A B)) z)
    [Module.FaithfullyFlat A B] {b : B} (hb : right A B b = left A B b * d.val)
    {a : A} (ha : b ∣ algebraMap A B a)
    (S : Type) [CommRing S] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
    [Algebra.Etale R S] (hs : IsUnit (algebraMap A S a)) :
    ∃ y : Sec (mid (gm R)) (test R S),
      atTest (proj (gm R)) _ y = res _ (arrow (incl R A S)) z := by
  let D := S ⊗[A] B
  haveI : Algebra.Etale R D := Algebra.Etale.comp R S _
  let f : B →ₐ[A] D := Algebra.TensorProduct.includeRight
  have he : (f.restrictScalars R).comp (incl R A B) =
      (incl R S D).comp (incl R A S) := by
    ext x
    exact (f.commutes x).trans (IsScalarTower.algebraMap_apply A S D x)
  apply h.descend hx _ (f.restrictScalars R) (incl R S D) he
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := S) (B := D)) hb
  apply isUnit_of_dvd_unit (map_dvd f ha)
  rw [f.commutes,IsScalarTower.algebraMap_apply A S D]
  exact hs.map _

theorem pid_lift (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A]
    [IsDomain A] [IsPrincipalIdealRing A] :
    Function.Surjective (atTest (proj (gm R)) (test R A)) := by
  intro z
  obtain ⟨B,_,_,_,_,_,_,x,hx⟩ := affine_lift (proj (gm R)) z
  haveI : Nontrivial B := (FaithfulSMul.algebraMap_injective A B).nontrivial
  obtain ⟨d,h⟩ := datum hx
  obtain ⟨u,hu⟩ := pid_solution d.val h.equation d.ne_zero
  obtain ⟨y,hy⟩ := h.descend hx (AlgHom.id R A) (AlgHom.id R B) (incl R A B)
    rfl (PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B)) hu u.isUnit
  rw [arrow_id,res_id] at hy
  exact ⟨y,hy⟩

theorem generic_lift [IsDomain A] (z : Sec (nextObj (gm R)) (test R A)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (S : Type) [CommRing S] [Algebra R S] [Algebra A S]
      [IsScalarTower R A S] [Algebra.Etale R S], IsUnit (algebraMap A S a) →
        ∃ y : Sec (mid (gm R)) (test R S),
          atTest (proj (gm R)) _ y = res _ (arrow (incl R A S)) z := by
  obtain ⟨B,_,_,_,_,_,_,x,hx⟩ := affine_lift (proj (gm R)) z
  haveI : Nontrivial B := (FaithfulSMul.algebraMap_injective A B).nontrivial
  obtain ⟨d,h⟩ := datum hx
  obtain ⟨b,a,ne,ha,hb⟩ := generic_solution d.val h.equation d.ne_zero
  exact ⟨a,ne,h.after_base_change hx hb ha⟩

end
end ConjectureE.SheafLift
