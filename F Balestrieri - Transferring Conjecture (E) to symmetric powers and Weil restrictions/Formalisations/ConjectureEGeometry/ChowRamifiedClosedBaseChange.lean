import ConjectureEGeometry.ChowRamifiedFibreStalk
import ConjectureEGeometry.ChowEtaleClosedBaseChange

/-! # Ramified pullback commutes with closed pushforward

A closed immersion induces an isomorphism on residue fields. Thus a
cartesian square along that immersion identifies entire residue fibres,
including their nilpotents and all point multiplicities.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureEGeometry.FlatCurvePullback
open ZeroCycles
noncomputable section
universe u

private theorem residueIso {C X : Scheme.{u}} (j : C ⟶ X) [IsPreimmersion j] (c : C) :
    IsIso (j.residueFieldMap c) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(j.residueFieldMap c).hom.injective, ?_⟩
  have H : Function.Surjective (X.residue (j c) ≫ j.residueFieldMap c) := by
    rw [Scheme.residue_residueFieldMap]
    exact (C.residue_surjective _).comp (j.stalkMap_surjective _)
  exact fun a => by obtain ⟨b,hb⟩ := H a; exact ⟨X.residue _ b,hb⟩

theorem fibreLength_atFibrePoint {X Y : Scheme.{u}} (f : Y ⟶ X) (x : X) (y : Y) (z : f.fiber x)
    (e : f y = x) (h : f.fiberι x z = y) : fibreLength f y =
      (Module.length ((f.fiber x).presheaf.stalk z) ((f.fiber x).presheaf.stalk z)).toNat := by
  subst x
  have hz : z = f.asFiber y := (f.fiberι (f y)).isEmbedding.injective (h.trans (f.fiberι_asFiber y).symm)
  rw [hz, fibreLength_eq_stalkLength]

theorem ringLength_congr {A B : CommRingCat.{u}} (e : A ≅ B) : Module.length A A = Module.length B B := by
  let r := e.commRingCatIsoToRingEquiv
  letI : Algebra A B := r.toRingHom.toAlgebra
  exact ((LinearEquiv.ofBijective (Algebra.linearMap A B) r.bijective).length_eq).trans
    (Module.length_eq_of_surjective (M := B) r.surjective)

/-- Fibre lengths are stable under base change by any preimmersion, at every point. -/
theorem fibreLength_closedBaseChange {C X Y Z : Scheme.{u}} (j : C ⟶ X) [IsPreimmersion j]
    (f : Y ⟶ X) (g : Z ⟶ C) (i : Z ⟶ Y) (cart : IsPullback g i j f) (w : Z) :
    fibreLength f (i w) = fibreLength g w := by
  let c := g w
  let m : g.fiber c ⟶ f.fiber (j c) := pullback.map g (C.fromSpecResidueField c) f (X.fromSpecResidueField (j c)) i (Spec.map (j.residueFieldMap c)) j cart.w (by simp)
  have pb := isPullback_fiberToSpecResidueField_of_isPullback cart.flip c
  letI := residueIso j c
  letI : IsIso m := pb.isIso_fst_of_isIso
  let z := g.asFiber w
  have square : m ≫ f.fiberι (j c) = g.fiberι c ≫ i := pullback.lift_fst ..
  have hw : f.fiberι (j c) (m z) = i w := by
    calc _ = i (g.fiberι c z) := congrArg (fun h : g.fiber c ⟶ Y => h z) square
         _ = _ := congrArg i (g.fiberι_asFiber w)
  rw [fibreLength_atFibrePoint f (j c) (i w) (m z) (congrArg (fun h : Z ⟶ X => h w) cart.w.symm) hw,
    fibreLength_eq_stalkLength]
  exact congrArg ENat.toNat (ringLength_congr (asIso (m.stalkMap z)))

/-- Pullback of arbitrary signed cycles, with all ramification multiplicities,
commutes with pushforward along a cartesian closed immersion. -/
theorem pull_closed_push {C X Y Z : Scheme.{u}} (j : C ⟶ X) [IsClosedImmersion j]
    (f : Y ⟶ X) [IsFinite f] (g : Z ⟶ C) [IsFinite g] (i : Z ⟶ Y) [IsClosedImmersion i]
    (cart : IsPullback g i j f) (z : ZeroCycles.Cycle C) :
    pullCycles f (pushforward j z) = pushforward i (pullCycles g z) := by
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro y
  change FreeAbelianGroup.coeff y _ = FreeAbelianGroup.coeff y _
  rw [coeff_pullCycles]
  by_cases hy : y.val ∈ Set.range i
  · obtain ⟨w,rfl⟩ := EtaleCurvePullback.closedPointPreimage i y hy
    have h : imagePoint f (imagePoint i w) = imagePoint j (imagePoint g w) :=
      Subtype.ext (congrArg (fun t : Z ⟶ X => t w.val) cart.w.symm)
    rw [h, EtaleCurvePullback.coeff_push_on, EtaleCurvePullback.coeff_push_on, coeff_pullCycles]
    exact congrArg (fun n : ℕ => FreeAbelianGroup.coeff (imagePoint g w) z * (n : ℤ))
      (fibreLength_closedBaseChange j f g i cart w.val)
  · have off : (imagePoint f y).val ∉ Set.range j := by
      rintro ⟨w, hw⟩
      obtain ⟨t,_,ht⟩ := Scheme.exists_preimage_of_isPullback cart w y.val hw
      exact hy ⟨t, ht⟩
    rw [EtaleCurvePullback.coeff_push_off j _ off, EtaleCurvePullback.coeff_push_off i y hy, zero_mul]

end
end ConjectureEGeometry.FlatCurvePullback
