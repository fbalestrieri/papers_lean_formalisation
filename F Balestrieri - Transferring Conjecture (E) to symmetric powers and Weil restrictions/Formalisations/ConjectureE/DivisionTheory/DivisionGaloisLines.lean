import ConjectureE.DivisionTheory.DivisionLineTorsor

/-! # Galois descent of line classes on a smooth proper variety with a rational point -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory.Division
open Hypersurface Infinitesimal ProjectiveSpace SheafLift
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.AffineCover
open CategoryTheory.Abelian Opposite
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

variable {X Y : Scheme.{0}} {R A : Type} [CommRing R] [CommRing A]
    {k E F : Type} [Field k] [Field E] [Field F] {m n r : ℕ}
local notation "pt" K:arg => Spec (CommRingCat.of K)

open SheafLift.RootTrace
attribute [local instance] direct_right direct_additive inverse_additive inverse_left field_etale
variable {p : X ⟶ pt k} (x : RationalPoint p) [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E]

def liftSection (x : RationalPoint p) (E : Type) [Field E] [Algebra k E] :
    pt E ⟶ scalarExtension E p :=
  pullback.lift (fieldExtensionMap E ≫ x.val) (𝟙 _)
    (by rw [Category.assoc,x.property,Category.comp_id,Category.id_comp])

theorem liftSection_over : liftSection x E ≫ (baseTest p E).hom = (test k E).hom ≫ x.val :=
  pullback.lift_fst ..

omit [FiniteDimensional k E] [IsGalois k E] in
theorem liftSection_snd : liftSection x E ≫ extensionStructure E p = 𝟙 _ :=
  pullback.lift_snd ..

theorem section_galois (g : Gal(E/k)) :
    liftSection x E ≫ (conjugate p g).left = (onField k E g).left ≫ liftSection x E := by
  apply pullback.hom_ext
  · have h : (onField k E g).left ≫ (test k E).hom = (test k E).hom :=
      MorphismProperty.Over.w _
    change (_ ≫ _) ≫ (baseTest p E).hom = (_ ≫ _) ≫ (baseTest p E).hom
    rw [Category.assoc,MorphismProperty.Over.w,liftSection_over,Category.assoc,
      liftSection_over,← Category.assoc,h]
  · change (_ ≫ _) ≫ extensionStructure E p = (_ ≫ _) ≫ extensionStructure E p
    rw [Category.assoc,conjugate_snd,← Category.assoc,liftSection_snd,Category.id_comp,
      Category.assoc,liftSection_snd]
    exact (Category.comp_id (onField k E g).left).symm

abbrev sectionMap (x : RationalPoint p) (E : Type) [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] :=
  ChainMap.fromPull x.val (inverseImageUnits x.val) (T := baseTest p E)
    (V := test k E) (liftSection x E) (liftSection_over x)

variable [CharZero k] [IsProper p] [GeometricallyIntegral p]

theorem section_units : Function.Bijective (sectionMap x E).coeff := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : IsProper (extensionStructure E p) :=
    inferInstanceAs (IsProper (pullback.snd p (fieldExtensionMap E)))
  haveI : GeometricallyIntegral (extensionStructure E p) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd p (fieldExtensionMap E)))
  haveI : GeometricallyIntegral (𝟙 (pt E)) := geometric_integral_id _
  have h := global_bijective (extensionStructure E p) (𝟙 (pt E)) (liftSection x E)
    (liftSection_snd x)
  have he := Units.map_bijective (f := (liftSection x E).appTop.hom.toMonoidHom) h
  change Function.Bijective (pull x.val (inverseImageUnits x.val) (U := baseTest p E)
    (V := test k E) _ (liftSection_over x))
  constructor
  · intro u v e
    obtain ⟨a,rfl⟩ := unit_image _ u
    obtain ⟨b,rfl⟩ := unit_image _ v
    rw [pull_units,pull_units] at e
    have hu := (show Function.Injective (unitSection _ (test k E)) from
      (sectionsUnits _).injective) e
    rw [he.1 hu]
  intro y
  obtain ⟨v,rfl⟩ := unit_image _ y
  obtain ⟨u,rfl⟩ := he.2 v
  exact ⟨unitSection _ _ u,pull_units _ _ _ _⟩

omit [CharZero k] [IsProper p] [GeometricallyIntegral p] in
theorem section_square_galois (g : Gal(E/k)) :
    (sectionMap x E).Square (sectionMap x E) (conjugate p g) (onField k E g) :=
  ChainMap.square _ _ _ _ _ _ _ _ (section_galois x g)

variable [Smooth p]

include x in
theorem finite_pic_injective : Function.Injective (cohomologicalPullback (extensionProjection E p) 1) := by
  haveI : Subsingleton (Pic.H (Brauer.topTest (pt k)).left) := line_field k
  let d := ChainMap.fromPull x.val (inverseImageUnits x.val) (T := Brauer.topTest X)
    (V := Brauer.topTest (pt k)) x.val ((Category.comp_id _).trans (Category.id_comp _).symm)
  have sq : (sectionMap x E).Square d (structureArrow p E) (overTop k E) :=
    ChainMap.square (T := baseTest p E) (U := Brauer.topTest X) (V := test k E)
      (W := Brauer.topTest (pt k)) x.val (inverseImageUnits x.val) (liftSection x E) (liftSection_over x)
      x.val ((Category.comp_id _).trans (Category.id_comp _).symm) (structureArrow p E)
      (overTop k E) (show liftSection x E ≫ (structureArrow p E).left =
        (overTop k E).left ≫ x.val from liftSection_over x)
  have hi := line_injective (base_torsor p E) (field_torsor k E) (sectionMap x E) (section_units x)
    (section_square_galois x) d sq
  exact hi

end
end ConjectureE.DivisionTheory.Division
