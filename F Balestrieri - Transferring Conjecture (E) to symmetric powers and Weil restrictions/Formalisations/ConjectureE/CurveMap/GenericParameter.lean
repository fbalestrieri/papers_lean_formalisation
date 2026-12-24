import ConjectureE.CurveMap.BoundaryOrder

/-! # Generic points on an open curve and the parameter ratio -/

open CategoryTheory AlgebraicGeometry ConjectureEGeometry
open ConjectureEGeometry.ChowFiniteOrder ConjectureEGeometry.PrincipalOrders
open ConjectureEGeometry.ChowPrincipalNorm ConjectureEGeometry.Chow
open scoped Polynomial
namespace ConjectureE.CurveMap
open Family
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false

section Field
variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]

theorem open_dominant (j : X ⟶ Y) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)⟩

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g] :
    pull (f ≫ g) = (pull f).comp (pull g) := by
  suffices h : CommRingCat.ofHom (pull (f ≫ g)) =
      CommRingCat.ofHom ((pull f).comp (pull g)) from CommRingCat.hom_ext_iff.mp h
  apply Spec.map_injective
  apply (cancel_mono (genericMorphism Z)).mp
  rw [pull_spec, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, pull_spec,
    pull_spec_assoc]

theorem pull_open_bijective (j : X ⟶ Y) [IsOpenImmersion j] [IsDominant j] :
    Function.Bijective (pull j) := by
  let e := Y.presheaf.stalkSpecializes (specializes_of_eq (generic_image j))
  haveI : IsIso e := stalkIso_of_eq (generic_image j)
  exact ConcreteCategory.bijective_of_isIso (e ≫ j.stalkMap (genericPoint X))

theorem generic_lift (j : X ⟶ Y) [IsOpenImmersion j] :
    ∃ w : Spec Y.functionField ⟶ X, w ≫ j = genericMorphism Y := by
  have h : Set.range (genericMorphism Y) ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    have he : x = IsLocalRing.closedPoint Y.functionField :=
      @Subsingleton.elim (PrimeSpectrum Y.functionField) inferInstance _ _
    exact ⟨genericPoint X, by rw [he, genericMorphism, Scheme.fromSpecStalk_closedPoint,
      genericPoint_eq_of_isOpenImmersion]⟩
  exact ⟨_, IsOpenImmersion.lift_fac j _ h⟩

end Field

variable {k F E : Type u} [Field k] [Field F] [Field E]

theorem coordinate_comp (φ : F →+* E) (w : Spec (.of F) ⟶ line k) :
    coordinate (Spec.map (CommRingCat.ofHom φ) ≫ w) = φ (coordinate w) := by
  unfold coordinate
  rw [Spec.preimage_comp, Spec.preimage_map]
  rfl

/-- The pullback of the coordinate along a generic open lift. -/
theorem coordinate_lift {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (j : X ⟶ Y) [IsOpenImmersion j] [IsDominant j]
    (w : Spec Y.functionField ⟶ X) (hw : w ≫ j = genericMorphism Y)
    (q : X ⟶ line k) :
    pull j (coordinate (w ≫ q)) = coordinate (genericMorphism X ≫ q) := by
  have e : Spec.map (CommRingCat.ofHom (pull j)) ≫ w = genericMorphism X := by
    apply (cancel_mono j).mp
    rw [Category.assoc, hw, pull_spec]
  rw [← coordinate_comp, ← Category.assoc, e]

theorem coordinate_line (k : Type u) [Field k] :
    coordinate (genericMorphism (line k)) =
      algebraMap k[X] (line k).functionField Polynomial.X := by
  unfold coordinate genericMorphism line
  rw [Spec.fromSpecStalk_eq', Spec.preimage_map]
  rfl

theorem line_ratio (k : Type u) [Field k] :
    ∃ r : (lineCurve k).scheme.functionFieldˣ,
      r.val = coordinate (genericMorphism (line k)) /
        (coordinate (genericMorphism (line k)) - 1) ∧
      principalDivisor (lineCurve k) r = atCycle (0 : k) - atCycle (1 : k) := by
  obtain ⟨r,hr,h⟩ := exists_line_function_value (0 : k) 1
  refine ⟨r, ?_, h⟩
  rw [coordinate_line, hr, map_zero, sub_zero, map_one, map_sub, map_one]

end
end ConjectureE.CurveMap
