import ConjectureE.Divisor.PointwiseUnits

/-! # Stalks of flat monomorphisms and lifting the generic point -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder
open scoped nonZeroDivisors
namespace ConjectureE.Divisor
open CurveMap Infinitesimal SheafLift UniqueFactorizationMonoid
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}}

theorem stalk_iso (f : S ⟶ X) [Mono f] [Flat f] (t : S) : IsIso (f.stalkMap t) := by
  let g := Spec.map (f.stalkMap t)
  haveI : Mono g := mono_of_mono_fac (Scheme.SpecMap_stalkMap_fromSpecStalk f (x := t))
  haveI : Flat g := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (Flat.stalkMap f _)
  haveI : Surjective g := by
    constructor
    intro w
    have e : g (IsLocalRing.closedPoint _) = IsLocalRing.closedPoint _ :=
      IsLocalRing.comap_closedPoint (f.stalkMap t).hom
    have h : w ⤳ g (IsLocalRing.closedPoint _) := by
      rw [e]
      exact IsLocalRing.specializes_closedPoint w
    obtain ⟨z,_,hz⟩ := Flat.generalizingMap g h
    exact ⟨z,hz⟩
  haveI : IsIso (Scheme.Spec.map (f.stalkMap t).op) := Flat.isIso_of_surjective_of_mono g
  haveI := isIso_of_reflects_iso (f.stalkMap t).op Scheme.Spec
  exact isIso_of_op _

theorem stalk_lift (f : S ⟶ X) [Mono f] [Flat f] {x : X} (hx : x ∈ Set.range f) :
    ∃ g : Spec (X.presheaf.stalk x) ⟶ S, g ≫ f = X.fromSpecStalk x := by
  obtain ⟨t,rfl⟩ := hx
  haveI := stalk_iso f t
  exact ⟨Spec.map (inv (f.stalkMap t)) ≫ S.fromSpecStalk t,
    by rw [Category.assoc,← Scheme.SpecMap_stalkMap_fromSpecStalk,← Spec.map_comp_assoc,
      IsIso.hom_inv_id,Spec.map_id,Category.id_comp]⟩

theorem flat_lift [IsIntegral X] [Nonempty S] (f : S ⟶ X) [Mono f] [Flat f] :
    ∃ g : Spec X.functionField ⟶ S, g ≫ f = genericMorphism X := by
  obtain ⟨t⟩ := ‹Nonempty S›
  obtain ⟨l,hl⟩ := stalk_lift f (Set.mem_range_self t)
  exact ⟨genericTo X (f t) ≫ l,by rw [Category.assoc,hl,genericTo_stalk]⟩

theorem section_value [IsIntegral X] [IsIntegral Y]
    (s : Y ⟶ X) (f : T ⟶ X) [Mono f] [Flat f]
    (g : Spec X.functionField ⟶ T) (hg : g ≫ f = genericMorphism X)
    (j : Spec Y.functionField ⟶ T) (hj : j ≫ f = genericMorphism Y ≫ s)
    (u : Γ(T,⊤)ˣ) :
    ∃ w, atField _ w = unitValue g u ∧ specialize s w = unitValue j u := by
  let y := genericPoint Y
  have h : s y ∈ Set.range f := by
    refine ⟨j (IsLocalRing.closedPoint _),?_⟩
    rw [← Scheme.Hom.comp_apply,hj,Scheme.Hom.comp_apply,genericMorphism,
      Scheme.fromSpecStalk_closedPoint]
  obtain ⟨l,hl⟩ := stalk_lift f h
  have H : j = Spec.map (s.stalkMap y) ≫ l := by
    apply (cancel_mono f).mp
    rw [Category.assoc,hl,Scheme.SpecMap_stalkMap_fromSpecStalk,hj]
  exact ⟨_,(unitValue_generic g f hg _ _ hl u).symm, by rw [H,unitValue_spec]⟩

end
end ConjectureE.Divisor
