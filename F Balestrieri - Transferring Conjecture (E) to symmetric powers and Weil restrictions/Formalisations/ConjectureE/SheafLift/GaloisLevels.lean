import ConjectureE.SheafLift.GaloisTests
import ConjectureE.SheafLift.RootComposition

/-! # Finite Galois extensions inside the geometric fibre -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {k K L M : Type} [Field k] [Field K] [Field L] [Field M]
    [Algebra k K] [Algebra k L] [Algebra k M] {X Y : Scheme.{0}} (p : X ⟶ space k)

theorem spec_over (f : K →ₐ[k] L) :
    spec f.toRingHom ≫ fieldExtensionMap K = fieldExtensionMap (K := k) L := by
  change _ ≫ spec (algebraMap k K) = spec (algebraMap k L)
  rw [spec_comp]
  exact congrArg spec f.comp_algebraMap

def scalarMap (f : K →ₐ[k] L) : scalarExtension L p ⟶ scalarExtension K p :=
  pullback.lift (extensionProjection L p) (extensionStructure L p ≫ spec f.toRingHom)
    (by rw [Category.assoc,spec_over]; exact pullback.condition)

@[reassoc] theorem scalarMap_fst (f : K →ₐ[k] L) :
    scalarMap p f ≫ extensionProjection K p = extensionProjection L p := pullback.lift_fst ..

@[reassoc] theorem scalarMap_snd (f : K →ₐ[k] L) :
    scalarMap p f ≫ extensionStructure K p = extensionStructure L p ≫ spec f.toRingHom :=
  pullback.lift_snd ..

theorem scalarMap_square (f : K →ₐ[k] L) :
    IsPullback (scalarMap p f) (extensionStructure L p) (extensionStructure K p) (spec f.toRingHom) := by
  apply IsPullback.of_right _ (scalarMap_snd p f)
    (show IsPullback (extensionProjection K p) (extensionStructure K p) p (fieldExtensionMap K)
      from IsPullback.of_hasPullback ..)
  rw [scalarMap_fst,spec_over]
  exact IsPullback.of_hasPullback ..

theorem scalarMap_comp (f : K →ₐ[k] L) (g : L →ₐ[k] M) :
    scalarMap p g ≫ scalarMap p f = scalarMap p (g.comp f) := by
  apply pullback.hom_ext
  · change _ ≫ extensionProjection K p = _ ≫ extensionProjection K p
    rw [Category.assoc,scalarMap_fst,scalarMap_fst,scalarMap_fst]
  · change _ ≫ extensionStructure K p = _ ≫ extensionStructure K p
    rw [Category.assoc,scalarMap_snd,scalarMap_snd_assoc,scalarMap_snd,spec_comp]
    rfl

theorem scalarMap_natural (i : Y ⟶ X) (f : K →ₐ[k] L) :
    scalarMap (i ≫ p) f ≫ LocalBaseChange.map K i p =
      LocalBaseChange.map L i p ≫ scalarMap p f := by
  apply pullback.hom_ext
  · change _ ≫ extensionProjection K p = _ ≫ extensionProjection K p
    rw [Category.assoc,LocalBaseChange.map_projection,scalarMap_fst_assoc,
      Category.assoc,scalarMap_fst,LocalBaseChange.map_projection]
  · change _ ≫ extensionStructure K p = _ ≫ extensionStructure K p
    rw [Category.assoc,LocalBaseChange.map_structure,scalarMap_snd,Category.assoc,scalarMap_snd,
      LocalBaseChange.map_structure_assoc]

abbrev Level (k : Type) [Field k] := FiniteGaloisIntermediateField k (AlgebraicClosure k)

variable {E F H : Level k}

abbrev toLevel (E : Level k) : scalarExtension (AlgebraicClosure k) p ⟶ (baseTest p E).left :=
  scalarMap p E.toIntermediateField.val

abbrev embedding (h : E ≤ F) : E →ₐ[k] F :=
  IntermediateField.inclusion (E := E.toIntermediateField) (F := F.toIntermediateField) h

abbrev down (h : E ≤ F) : baseTest p F ⟶ baseTest p E :=
  MorphismProperty.Over.homMk (scalarMap p (embedding h)) (scalarMap_fst ..)

theorem down_comp (h : E ≤ F) (e : F ≤ H) :
    down p e ≫ down p h = down p (h.trans e) :=
  MorphismProperty.Over.Hom.ext (scalarMap_comp p (embedding h) (embedding e))

theorem down_level (h : E ≤ F) :
    toLevel p F ≫ (down p h).left = toLevel p E :=
  scalarMap_comp p (embedding h) F.toIntermediateField.val

theorem level_fst (E : Level k) : toLevel p E ≫ (baseTest p E).hom =
    extensionProjection (AlgebraicClosure k) p := scalarMap_fst ..

abbrev restrictGal (_h : E ≤ F) (g : Gal(F/k)) : Gal(E/k) :=
  AlgEquiv.restrictNormalHom E (g.liftNormal (AlgebraicClosure k))

theorem restrictGal_apply (h : E ≤ F) (g : Gal(F/k)) (x : E) :
    embedding h (restrictGal h g x) = g (embedding h x) := by
  apply Subtype.ext
  exact (AlgEquiv.restrictNormalHom_apply E.toIntermediateField _ x).trans
    (g.liftNormal_commutes (AlgebraicClosure k) (embedding h x))

theorem conjugate_down (h : E ≤ F) (g : Gal(F/k)) :
    conjugate p g ≫ down p h = down p h ≫ conjugate p (restrictGal h g) := by
  apply MorphismProperty.Over.Hom.ext
  change scalarMap p g.toAlgHom ≫ scalarMap p (embedding h) =
    scalarMap p (embedding h) ≫ scalarMap p (restrictGal h g).toAlgHom
  rw [scalarMap_comp,scalarMap_comp]
  exact congrArg (scalarMap p) (AlgHom.ext fun x => (restrictGal_apply h g x).symm)

theorem restrictGal_mul (h : E ≤ F) (g t : Gal(F/k)) :
    restrictGal h (g*t) = restrictGal h g * restrictGal h t := by
  apply AlgEquiv.ext
  intro x
  apply (embedding h).injective
  change embedding h (restrictGal h (g*t) x) =
    embedding h (restrictGal h g (restrictGal h t x))
  rw [restrictGal_apply,restrictGal_apply,restrictGal_apply]
  rfl

theorem conjugate_level (g : Gal(E/k)) :
    scalarAutomorphism p (g.liftNormal (AlgebraicClosure k)) ≫ toLevel p E =
      toLevel p E ≫ (conjugate p g).left := by
  change scalarMap p (g.liftNormal (AlgebraicClosure k)).toAlgHom ≫ scalarMap p E.toIntermediateField.val =
    scalarMap p E.toIntermediateField.val ≫ scalarMap p g.toAlgHom
  rw [scalarMap_comp,scalarMap_comp]
  exact congrArg (scalarMap p) (AlgHom.ext (fun x => g.liftNormal_commutes (AlgebraicClosure k) x))

variable (n : ℕ)

abbrev geoClass (E : Level k) := geometricClass n (extensionProjection (AlgebraicClosure k) p)
  (toLevel p E) (level_fst p E)

abbrev memberMap (i : Y ⟶ X) (E : Level k) : ChainMap
    (rootsOfUnity X n) (baseTest p E) (rootsOfUnity Y n) (baseTest (i ≫ p) E) :=
  rootsMap n i (LocalBaseChange.map E i p) (LocalBaseChange.map_projection E i p)

theorem geoClass_down (h : E ≤ F) (x : Sec (two (rootsOfUnity X n)) (baseTest p E)) :
    geoClass p n F (res _ (down p h) x) = geoClass p n E x :=
  geometric_res n _ _ _ _ _ _ (down_level p h) x

theorem geoClass_conjugate (g : Gal(E/k)) (x : Sec (two (rootsOfUnity X n)) (baseTest p E)) :
    geoClass p n E (res _ (conjugate p g) x) =
      rootsGaloisAction p n 2 (g.liftNormal (AlgebraicClosure k)) (geoClass p n E x) := by
  have he : (toLevel p E ≫ (conjugate p g).left) ≫ (baseTest p E).hom =
      extensionProjection (AlgebraicClosure k) p := by
    rw [Category.assoc,MorphismProperty.Over.w,level_fst]
  exact (geometric_res n _ _ (level_fst p E) _ he _ rfl x).trans
    (geometric_natural n _ _ _ (level_fst p E) x _ _ he (conjugate_level p g)).symm

theorem geoClass_member (i : Y ⟶ X) (x : Sec (two (rootsOfUnity X n)) (baseTest p E)) :
    geoClass (i ≫ p) n E ((memberMap p n i E).second x) =
      geometricPullback p i n (geoClass p n E x) := by
  let j := LocalBaseChange.map (AlgebraicClosure k) i p
  have he : (j ≫ toLevel p E) ≫ (baseTest p E).hom =
      j ≫ extensionProjection (AlgebraicClosure k) p := by rw [Category.assoc,level_fst]
  exact (geometric_square n i _ _ (LocalBaseChange.map_projection E i p)
      _ (level_fst (i ≫ p) E) _ _ he (scalarMap_natural p i E.toIntermediateField.val) x).trans
    (geometric_natural n _ j _ (level_fst p E) x _ _ he rfl).symm

theorem geoClass_global (E : Level k) (x : global (two (rootsOfUnity X n))) :
    geoClass p n E (res _ (structureArrow p E) x) = geomRestriction p n (cohom _ x) := by
  exact (geometric_res n _ _ (level_fst p E) _ (Category.comp_id _)
    (structureArrow p E) (level_fst p E) x).trans (roots_cohom n _ x)

end
end ConjectureE.SheafLift
