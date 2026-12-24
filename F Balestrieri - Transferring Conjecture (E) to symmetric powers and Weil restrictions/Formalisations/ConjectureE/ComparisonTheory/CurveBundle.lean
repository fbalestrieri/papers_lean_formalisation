import ConjectureE.GeometricCohomology.SingularDirectImage

/-! # Local products and morphisms of fibrations -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.BundleLeray

open CategoryTheory TopologicalSpace Topology Filter
open Direct Cohomology Excision Subdivision
open scoped Simplicial

variable {X Y B C : TopCat.{0}} {f : X ⟶ B} {q : Y ⟶ C} {g : Y ⟶ X}
    {h : C ⟶ B} {s : C ⟶ Y} {K : Type} [CommRing K] {n k : ℕ}

/-- Local triviality. The fibre model may vary between charts. -/
def LocalProduct (f : X ⟶ B) : Prop :=
  ∀ x : B, ∃ (U : Set B) (_ : IsOpen U) (_ : x ∈ U) (F : TopCat.{0})
    (e : over f U ≃ₜ U × F), ∀ z, (e z).1.val = f z.val

/-- The restriction of a morphism of fibrations to a single fibre. -/
def onFibre (w : g ≫ f = q ≫ h) (y : C) : fibre q y ⟶ fibre f (h y) :=
  TopCat.ofHom ⟨fun z => ⟨g z.val,
    (congrArg (fun m : Y ⟶ B => m z.val) w).trans (congrArg h (show q z.val = y from z.property))⟩,
    (g.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
