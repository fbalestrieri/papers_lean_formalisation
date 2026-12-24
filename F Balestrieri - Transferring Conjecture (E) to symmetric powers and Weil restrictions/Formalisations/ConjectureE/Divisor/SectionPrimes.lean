import ConjectureE.Divisor.VerticalDivisors

/-! # Vertical prime elements along a section -/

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

variable {x : X}

theorem prime_at [IsIntegral X] (h : x ≠ genericPoint X)
    [UniqueFactorizationMonoid (X.presheaf.stalk x)] :
    ∃ a : X.presheaf.stalk x, Prime a := by
  let Q := IsLocalRing.closedPoint (X.presheaf.stalk x)
  have ne : Q.asIdeal ≠ ⊥ := fun e => h
    (Scheme.fromSpecStalk_closedPoint.symm.trans ((center_generic Q).mpr e))
  obtain ⟨a,_,ha⟩ := Q.isPrime.exists_mem_prime_of_ne_bot ne
  exact ⟨a,ha⟩

theorem stalk_unit {y : X} (h : y ⤳ x) (e : y = x) (a : X.presheaf.stalk x) :
    IsUnit (X.presheaf.stalkSpecializes h a) → IsUnit a := by
  subst y
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact id

theorem vertical_dvd (f : X ⟶ Y)
    {a : X.presheaf.stalk x} (ha : Prime a) (e : f (primePoint ha) = f x)
    {b : Y.presheaf.stalk (f x)} (hb : ¬ IsUnit b) : a ∣ f.stalkMap x b := by
  rw [← prime_nonunit ha,← Scheme.Hom.stalkSpecializes_stalkMap_apply]
  exact fun hu => hb (stalk_unit _ e b (IsLocalHom.map_nonunit _ hu))

theorem section_iso (s : Y ⟶ X) (f : X ⟶ Y) (hs : s ≫ f = 𝟙 Y) (y : Y) :
    IsIso (f.stalkMap (s y) ≫ s.stalkMap y) := by
  rw [← Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_congr_hom _ _ hs,
    Scheme.Hom.stalkMap_id]
  erw [Category.comp_id]
  exact Iso.isIso_hom _

theorem vertical_prime [IsIntegral Y] (s : Y ⟶ X) (f : X ⟶ Y) (hs : s ≫ f = 𝟙 Y)
    {y : Y} (hy : y ≠ genericPoint Y)
    [∀ t : Y, UniqueFactorizationMonoid (Y.presheaf.stalk t)]
    {a : X.presheaf.stalk (s y)} (ha : Prime a) (e : f (primePoint ha) = y) :
    Prime (s.stalkMap y a) := by
  have E : f (s y) = y := congrArg (fun u : Y ⟶ Y => u y) hs
  obtain ⟨b,hb⟩ := prime_at (show f (s y) ≠ genericPoint Y by rwa [E])
  let g := f.stalkMap (s y) ≫ s.stalkMap y
  haveI : IsIso g := section_iso s f hs y
  have hp : Prime (g b) := (MulEquiv.prime_iff (asIso g).commRingCatIsoToRingEquiv).mpr hb
  have hd : s.stalkMap y a ∣ g b :=
    map_dvd (s.stalkMap y).hom (vertical_dvd f ha (e.trans E.symm) hb.not_unit)
  exact ((hp.irreducible.dvd_iff.mp hd).resolve_left fun h =>
    ha.not_unit (IsLocalHom.map_nonunit _ h)).prime hp

end
end ConjectureE.Divisor
