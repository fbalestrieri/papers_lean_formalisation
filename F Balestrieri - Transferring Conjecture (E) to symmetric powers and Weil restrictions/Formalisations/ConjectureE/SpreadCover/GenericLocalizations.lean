import ConjectureE.SpreadCover.LocalizedClosure

/-! # Localizations on affine charts of a base change -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder
open scoped nonZeroDivisors
namespace ConjectureE.SpreadCover
open CurveMap Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B C : CommRingCat.{0}}

def Localized (f : A ⟶ C) : Prop :=
  ∃ M : Submonoid A, letI := f.hom.toAlgebra; IsLocalization M C

theorem Localized.pushout {s : R ⟶ B} {u : R ⟶ A} {w : B ⟶ C} {v : A ⟶ C}
    (loc : Localized s) (h : IsPushout u s v w) : Localized v := by
  obtain ⟨M,hs⟩ := loc
  exact ⟨M.map u.hom,loc_pushout h M hs⟩

theorem Localized.iso {s : R ⟶ B} {u : R ⟶ A} {w : B ⟶ C} {v : A ⟶ C}
    [IsIso u] [IsIso w] (loc : Localized s) (e : u ≫ v = s ≫ w) : Localized v :=
  loc.pushout (IsPushout.of_horiz_isIso ⟨e⟩)

theorem Localized.spec {s : R ⟶ B} (loc : Localized s) :
    Localized (Spec.map s).appTop :=
  loc.iso (Scheme.ΓSpecIso_inv_naturality s).symm

end
end ConjectureE.SpreadCover
