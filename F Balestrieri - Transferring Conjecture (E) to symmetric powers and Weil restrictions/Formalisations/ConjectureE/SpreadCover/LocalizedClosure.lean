import ConjectureE.SheafLift.AffineTests

/-! # Integral closure over a localization -/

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

variable {R A C B D : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B]
    [CommRing D]

theorem etale_at_of_localization (M : Submonoid D) [Algebra A D] [Algebra D B]
    [Algebra A B] [IsScalarTower A D B] [IsLocalization M B]
    [Algebra.FormallyEtale A B] (z : PrimeSpectrum B) :
    Algebra.IsEtaleAt A ((PrimeSpectrum.comap (algebraMap D B) z).asIdeal) := by
  let L := Localization.AtPrime z.asIdeal
  let p := z.asIdeal.comap (algebraMap D B)
  haveI : IsLocalization.AtPrime L p :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M L z.asIdeal
  haveI : Algebra.FormallyEtale B L := Algebra.FormallyEtale.of_isLocalization z.asIdeal.primeCompl
  haveI : Algebra.FormallyEtale A L := Algebra.FormallyEtale.comp A B L
  exact Algebra.FormallyEtale.of_equiv
    ((IsLocalization.algEquiv p.primeCompl L (Localization.AtPrime p)).restrictScalars A)

theorem loc_pushout {R F A C : CommRingCat.{0}} {u : R ⟶ A} {s : R ⟶ F}
    {v : A ⟶ C} {w : F ⟶ C} (h : IsPushout u s v w) (M : Submonoid R)
    (hs : letI := s.hom.toAlgebra; IsLocalization M F) :
    letI := v.hom.toAlgebra
    IsLocalization (M.map u.hom) C := by
  letI := s.hom.toAlgebra
  letI := u.hom.toAlgebra
  letI := v.hom.toAlgebra
  letI := w.hom.toAlgebra
  letI := (u ≫ v).hom.toAlgebra
  letI : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R F C :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  haveI : IsLocalization M F := hs
  exact (Algebra.isLocalization_iff_isPushout M F).mpr
    (CommRingCat.isPushout_iff_isPushout.mp h)

end
end ConjectureE.SpreadCover
