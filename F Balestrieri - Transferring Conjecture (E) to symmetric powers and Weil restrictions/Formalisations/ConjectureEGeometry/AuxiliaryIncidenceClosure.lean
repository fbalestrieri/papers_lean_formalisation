import ConjectureEGeometry.GlobalGraph

/-! # Closing an incidence graph in a relative product

For an open immersion into a parameter scheme, forming the relative product
preserves the open immersion. The schematic closure of the graph restricts to
the original family over that open.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.AuxiliaryIncidence
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
variable {S U Y X V I : Scheme.{u}} (s : Y ⟶ S) (r : X ⟶ S)

-- Product with X over S, covariantly in the first factor.
def productMap (j : U ⟶ Y) : pullback (j ≫ s) r ⟶ pullback s r :=
  pullback.lift (pullback.fst (j ≫ s) r ≫ j) (pullback.snd (j ≫ s) r) (by
    rw [Category.assoc]; exact pullback.condition)

@[reassoc (attr := simp)] theorem productMap_fst (j : U ⟶ Y) :
    productMap s r j ≫ pullback.fst s r = pullback.fst _ _ ≫ j := pullback.lift_fst ..
@[reassoc (attr := simp)] theorem productMap_snd (j : U ⟶ Y) :
    productMap s r j ≫ pullback.snd s r = pullback.snd _ _ := pullback.lift_snd ..

theorem productMap_cartesian (j : U ⟶ Y) :
    IsPullback (productMap s r j) (pullback.fst (j ≫ s) r) (pullback.fst s r) j :=
  IsPullback.of_right (h₁₂ := pullback.snd s r) (h₂₂ := s)
    (by rw [productMap_snd]; exact (IsPullback.of_hasPullback (j ≫ s) r).flip)
    (productMap_fst s r j) (IsPullback.of_hasPullback s r).flip

instance productMap_open (j : U ⟶ Y) [IsOpenImmersion j] : IsOpenImmersion (productMap s r j) :=
  MorphismProperty.of_isPullback (productMap_cartesian s r j).flip inferInstance

variable (j : U ⟶ Y) [IsOpenImmersion j] (g : I ⟶ pullback (j ≫ s) r) [IsClosedImmersion g]
private abbrev toAmbient := g ≫ productMap s r j
/-- The schematic closure of the graph in Y × X. -/
abbrev closureInProduct := (toAmbient s r j g).imageι
abbrev closureParameter := closureInProduct s r j g ≫ pullback.fst s r
abbrev closureEvaluation := closureInProduct s r j g ≫ pullback.snd s r

variable [QuasiCompact (g ≫ productMap s r j)]

/-- The closure, viewed over Y, restricts to the original family over U. -/
theorem closure_over_configuration :
    IsPullback (toAmbient s r j g).toImage (g ≫ pullback.fst (j ≫ s) r) (closureParameter s r j g) j :=
  (Incidence.closure_square g (productMap s r j)).flip.paste_vert (productMap_cartesian s r j)

end
end ConjectureEGeometry.AuxiliaryIncidence
