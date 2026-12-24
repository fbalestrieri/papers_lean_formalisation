import Transfer.PushdownScalar

/-! # Chow congruences at isomorphic extensions

An approximation at a named completion is also an approximation over
its canonical tensor factor. The transport is compatible with ordinary
Chow groups, including the archimedean factors.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.WeilEvaluation
namespace ConjectureE.Transfer.Pushdown
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

section IteratedBaseChange

variable {L : Type} [Field L] {Y : Scheme.{0}} (q : Y ⟶ Spec (.of L))
    {E W : Type} [Field E] [Field W] [Algebra L E] [Algebra L W]

/-- View the point over a field isomorphic to its field of definition. -/
def along (e : E ≃ₐ[L] W) (x : RationalPoint (structureMap E q)) :
    RationalPoint (structureMap W q) :=
  ⟨liftPoint q (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ x.val ≫ projection E q)
    (by
      rw [Category.assoc,Category.assoc,show projection E q ≫ q =
        structureMap E q ≫ toBase L E from pullback.condition,
        ← Category.assoc x.val,x.property,Category.id_comp]
      unfold toBase
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext e.toAlgHom.comp_algebraMap)),pullback.lift_snd ..⟩

@[reassoc] theorem along_projection (e : E ≃ₐ[L] W) (x : RationalPoint (structureMap E q)) :
    (along q e x).val ≫ projection W q =
      Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ x.val ≫ projection E q :=
  pullback.lift_fst ..

variable [IsProper q] [CharZero L]

theorem scalarExtension_trans [Algebra W E] [IsScalarTower L W E] [CharZero W] (a : CH0 q) :
    CH0.push (structureMap E (structureMap W q)) (structureMap E q)
      (iteratedExtensionIso W E q).hom (iteratedExtensionIso_structure W E q)
      (CH0.scalarExtension E (structureMap W q) (CH0.scalarExtension W q a)) =
    CH0.scalarExtension E q a := by
  obtain ⟨z,rfl⟩ := CH0.mk_surjective _ a
  letI := LocallyOfFiniteType.jacobsonSpace (structureMap E q)
  rw [CH0.scalarExtension_mk,CH0.scalarExtension_mk,CH0.push_mk,CH0.scalarExtension_mk,
    baseChange_eq_localize,baseChange_eq_localize,baseChange_eq_localize]
  exact congrArg (CH0.mk _) (localize_iterated W E q z)

theorem scalarExtension_congr [Algebra W E] [IsScalarTower L W E] [CharZero W]
    {a : CH0 q} {n : ℕ} (x : RationalPoint (structureMap E q))
    (y : RationalPoint (structureMap W q))
    (hy : toBase W E ≫ y.val ≫ projection W q = x.val ≫ projection E q)
    (h : ModN.mkQ n (CH0.scalarExtension W q a) = ModN.mkQ n (RationalPoint.cls _ y)) :
    ModN.mkQ n (CH0.scalarExtension E q a) = ModN.mkQ n (RationalPoint.cls _ x) := by
  let i := iteratedExtensionIso W E q
  have hi : i.hom ≫ structureMap E q = structureMap E (structureMap W q) :=
    iteratedExtensionIso_structure W E q
  have eq : RationalPoint.image _ _ i.hom hi (RationalPoint.extend _ E y) = x := by
    apply Subtype.ext
    apply pullback.hom_ext
    · change ((RationalPoint.extend _ E y).val ≫ i.hom) ≫ projection E q = _
      rw [Category.assoc,show i.hom ≫ projection E q =
        projection E (structureMap W q) ≫ projection W q from iteratedExtensionIso_projection W E q,
        ← Category.assoc,show (RationalPoint.extend _ E y).val ≫ projection E (structureMap W q) =
          toBase W E ≫ y.val from pullback.lift_fst ..,Category.assoc]
      exact hy
    · exact (RationalPoint.image _ _ i.hom hi (RationalPoint.extend _ E y)).property.trans
        x.property.symm
  rw [← scalarExtension_trans (W := W) (E := E) q a,← eq,← RationalPoint.push, RationalPoint.extend_cls]
  exact congrArg (reduceMap (dvd_refl n) ((CH0.push _ _ i.hom hi).comp
    (CH0.scalarExtension E (structureMap W q)))) h

theorem scalarExtension_congr_equiv [CharZero W] (e : E ≃ₐ[L] W)
    {a : CH0 q} {n : ℕ} (x : RationalPoint (structureMap E q))
    (h : ModN.mkQ n (CH0.scalarExtension W q a) =
      ModN.mkQ n (RationalPoint.cls _ (along q e x))) :
    ModN.mkQ n (CH0.scalarExtension E q a) = ModN.mkQ n (RationalPoint.cls _ x) := by
  letI : Algebra W E := e.symm.toRingEquiv.toRingHom.toAlgebra
  haveI : IsScalarTower L W E := IsScalarTower.of_algebraMap_eq fun t => (e.symm.commutes t).symm
  apply scalarExtension_congr q x (along q e x) _ h
  rw [along_projection,← Category.assoc,toBase,← Spec.map_comp]
  have hi : CommRingCat.ofHom e.toRingEquiv.toRingHom ≫ CommRingCat.ofHom (algebraMap W E) =
      𝟙 (CommRingCat.of E) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun t => e.symm_apply_apply t
  rw [hi,Spec.map_id,Category.id_comp]

end IteratedBaseChange

section Fields

variable {F : Type} [Field F] {X : Scheme.{0}} (p : X ⟶ Spec (.of F))
    (L K E : Type) [Field L] [Field K] [Field E] [Algebra F L] [Algebra F K]
    [Algebra F E] [Algebra L E] [Algebra K E] [IsScalarTower F L E] [IsScalarTower F K E]

/-- A point over a local factor, regarded as a point of the global
extension after base change to the same factor. -/
def untranspose (x : RationalPoint (structureMap E (structureMap K p))) :
    RationalPoint (structureMap E (structureMap L p)) :=
  RationalPoint.image _ _ (transpose p L K E).inv (by
    rw [← transpose_structure p L K E,Iso.inv_hom_id_assoc]) x

@[reassoc] theorem untranspose_projection (x : RationalPoint (structureMap E (structureMap K p))) :
    (untranspose p L K E x).val ≫ projection E (structureMap L p) ≫ projection L p =
    x.val ≫ projection E (structureMap K p) ≫ projection K p := by
  change (x.val ≫ (transpose p L K E).inv) ≫ _ = _
  rw [← transpose_projection p L K E,Category.assoc,Iso.inv_hom_id_assoc]

theorem transpose_congr [IsProper p] {a : CH0 (structureMap E (structureMap L p))} {n : ℕ}
    (x : RationalPoint (structureMap E (structureMap K p)))
    (h : ModN.mkQ n a = ModN.mkQ n (RationalPoint.cls _ (untranspose p L K E x))) :
    ModN.mkQ n (transposeChow p L K E a) = ModN.mkQ n (RationalPoint.cls _ x) := by
  refine (congrArg (reduceMap (dvd_refl n) (transposeChow p L K E)) h).trans ?_
  change ModN.mkQ n (transposeChow p L K E (RationalPoint.cls _ (untranspose p L K E x))) = _
  rw [transposeChow,RationalPoint.push]
  apply congrArg (ModN.mkQ n)
  apply congrArg (RationalPoint.cls _)
  apply Subtype.ext
  change (x.val ≫ (transpose p L K E).inv) ≫ (transpose p L K E).hom = _
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]

end Fields

end
end ConjectureE.Transfer.Pushdown
