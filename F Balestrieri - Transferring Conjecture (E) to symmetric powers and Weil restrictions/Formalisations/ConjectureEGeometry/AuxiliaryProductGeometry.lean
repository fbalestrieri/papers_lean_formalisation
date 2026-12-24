import ConjectureEGeometry.SeveriBrauerProduct
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Geometric integrality of finite relative products

The composition criterion for smooth families with geometrically integral
fibres gives the result for a finite product by induction. We also prove
integrality of projective space and descent of integrality along flat
surjections.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.AuxiliaryProduct
open EtaleBrauer
noncomputable section
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projective n-space is integral, including when n = 0. -/
theorem projectiveSpace_integral (K : Type u) [Field K] (n : ℕ) :
    IsIntegral (Proj (projGrading K n)) := by
  let G := projGrading K n
  let x : ProjectiveSpectrum G := standardPoint K n (IsLocalRing.closedPoint K)
  let η : ProjectiveSpectrum G := ⟨⊥, by change (⊥ : Ideal (MvPolynomial (Fin (n+1)) K)).IsPrime; infer_instance,
    fun h => x.not_irrelevant_le (h.trans bot_le)⟩
  have dense : closure ({η} : Set (ProjectiveSpectrum G)) = Set.univ := by
    apply Set.eq_univ_of_forall
    exact fun z => (ProjectiveSpectrum.le_iff_mem_closure G η z).mp (show η.asHomogeneousIdeal ≤ z.asHomogeneousIdeal from bot_le)
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  constructor
  · change IrreducibleSpace (ProjectiveSpectrum G)
    exact { toNonempty := ⟨η⟩, isPreirreducible_univ := dense ▸ (isIrreducible_singleton (x := η)).closure.2 }
  · apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro z
    let M := z.asHomogeneousIdeal.toIdeal.primeCompl
    let e := Proj.stalkIso' G z
    letI : _root_.IsReduced (HomogeneousLocalization G M) := isReduced_of_injective
      (algebraMap (HomogeneousLocalization G M) (Localization M)) (HomogeneousLocalization.val_injective M)
    exact isReduced_of_injective e.toRingHom e.injective

/-- Integrity descends through a surjective flat morphism. -/
theorem integral_of_flat_surjective {A B : Scheme.{u}} (f : A ⟶ B) [Flat f] [Surjective f] [IsIntegral A] :
    IsIntegral B := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced B).mpr
  refine ⟨f.surjective.irreducibleSpace f.continuous, ?_⟩
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro y
  obtain ⟨x,rfl⟩ := f.surjective y
  let g := (f.stalkMap x).hom
  letI := g.toAlgebra
  let R := B.presheaf.stalk (f x)
  let S := A.presheaf.stalk x
  letI : Module.Flat R S := Flat.stalkMap f x
  letI : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  letI : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact isReduced_of_injective g (FaithfulSMul.algebraMap_injective R S)

private local instance : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) IsIntegral :=
  ⟨fun e h => @IsIntegral.of_isIso _ _ h e.hom _⟩

variable {Y : Scheme.{u}}

/-- Composition of a smooth family with integral geometric fibres and
a locally finite type family with integral geometric fibres. -/
theorem geometricallyIntegral_comp_of_smooth {X Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Smooth f] [GeometricallyIntegral f] [LocallyOfFiniteType g] [GeometricallyIntegral g] :
    GeometricallyIntegral (f ≫ g) := by
  constructor
  apply (geometrically_iff_of_isClosedUnderIsomorphisms (P := IsIntegral) (f := f ≫ g)).mpr
  intro K _ t
  let b := pullback.fst g t
  letI : IsIntegral (pullback g t) := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := g)) K t
  letI : IsLocallyNoetherian (pullback g t) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g t)
  letI : IsIntegral (pullback f b) := inferInstance
  have sq := (IsPullback.of_hasPullback f b).paste_vert (IsPullback.of_hasPullback g t)
  exact IsIntegral.of_isIso sq.isoPullback.hom

private local instance : MorphismProperty.IsMultiplicative (@Smooth : MorphismProperty Scheme.{u}) where
  id_mem S := inferInstanceAs (Smooth (𝟙 S))

/-- The actual finite relative product of smooth families with integral
geometric fibres again has integral geometric fibres. -/
theorem product_geometricallyIntegral {n : ℕ} (B : Fin n → Over Y)
    (smooth : ∀ i, Smooth (B i).hom) (integral : ∀ i, GeometricallyIntegral (B i).hom) :
    GeometricallyIntegral (product B).hom := by
  induction n with
  | zero =>
    change GeometricallyIntegral (𝟙 Y)
    constructor
    apply (geometrically_iff_of_isClosedUnderIsomorphisms (P := IsIntegral) (f := 𝟙 Y)).mpr
    intro K _ t
    exact IsIntegral.of_isIso (inv (pullback.snd (𝟙 Y) t))
  | succ n ih =>
    let T (i : Fin n) := B i.succ
    haveI : Smooth (B 0).hom := smooth 0
    haveI : GeometricallyIntegral (B 0).hom := integral 0
    haveI : Smooth (product T).hom := property_product (@Smooth) T (fun i => smooth i.succ)
    haveI : GeometricallyIntegral (product T).hom := ih T (fun i => smooth i.succ) (fun i => integral i.succ)
    exact geometricallyIntegral_comp_of_smooth (pullback.fst (B 0).hom (product T).hom) (B 0).hom

end
end ConjectureEGeometry.AuxiliaryProduct
