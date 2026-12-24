import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-! # The cohomological Brauer group in equation (E)

For each scheme X, take the abelian sheaf associated to the presheaf of
units of regular functions on the small étale site. The group in (E) is
the torsion subgroup of the second cohomology group of this sheaf.
-/
open CategoryTheory AlgebraicGeometry

namespace ConjectureEGeometry.EtaleBrauer
universe u
noncomputable section

def unitsPresheaf (X : Scheme.{u}) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙
    forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

def multiplicativeGroup (X : Scheme.{u}) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (presheafToSheaf _ _).obj (unitsPresheaf X)

abbrev Brauer (X : Scheme.{u}) : Type u :=
  ↥(AddCommGroup.torsion (Sheaf.H.{u} (multiplicativeGroup X) 2))

end
end ConjectureEGeometry.EtaleBrauer
