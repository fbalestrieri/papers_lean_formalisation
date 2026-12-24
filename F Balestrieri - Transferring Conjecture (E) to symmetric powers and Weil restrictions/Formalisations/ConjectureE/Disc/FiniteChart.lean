import ConjectureE.Disc.RecoverArcs

/-! # An affine presentation of the pullback of a finite morphism -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped PowerSeries TensorProduct
namespace ConjectureE.Disc
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

attribute [local instance] seriesScalars finite free genericAlgebra genericSeriesScalars genericFieldScalars
  genericFinite genericPushout

variable {R : Type} [CommRing R] {W Y : Scheme.{0}} (f : W ⟶ Y)
    (t : Spec (.of R) ⟶ Y)

/-- Affine coordinates on a finite family after pullback. -/
structure FiniteChart where
  ring : CommRingCat.{0}
  [algebra : Algebra R ring]
  [finite : Module.Finite R ring]
  lift : Spec ring ⟶ W
  sq : IsPullback lift (base R ring) f t

namespace FiniteChart
attribute [instance] algebra finite

def ofFinite [IsFinite f] : FiniteChart f t := by
  let Z := pullback f t
  let s := pullback.snd f t
  letI : IsAffine Z := isAffine_of_isAffineHom s
  let C := Γ(Z,⊤)
  let e := Z.isoSpec.inv
  let φ := Spec.preimage (e ≫ s)
  letI : Algebra R C := φ.hom.toAlgebra
  have he : e ≫ s = base R C := (Spec.map_preimage _).symm
  haveI : IsFinite (Spec.map φ) := by dsimp [φ]; rw [Spec.map_preimage]; infer_instance
  haveI : Module.Finite R C := (IsFinite.SpecMap_iff φ).mp inferInstance
  refine ⟨C,e ≫ pullback.fst f t, IsPullback.of_iso_pullback ⟨?_⟩ Z.isoSpec.symm rfl he⟩
  rw [← he, Category.assoc, pullback.condition,Category.assoc]

variable {f t}

theorem field_rank [IsFinite f] [Flat f] {F A : Type} [Field F] [CommRing A] [Algebra F A]
    [Module.Finite F A] {a : Spec (.of A) ⟶ W} {v : Spec (.of F) ⟶ Y}
    (sq : IsPullback a (base F A) f v) :
    Module.finrank F A = f.finrank (v (IsLocalRing.closedPoint F)) := by
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ sq]
  exact ((Scheme.Hom.finrank_SpecMap_algebraMap F A _).trans
    (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := F) (M := A)) _)).symm

end FiniteChart

variable {F C : Type} [Field F] [CommRing C] [Algebra F⟦X⟧ C]

abbrev originAlgebra (F : Type) [Field F] : Algebra F⟦X⟧ F :=
  (PowerSeries.constantCoeff (R := F)).toAlgebra
attribute [local instance] originAlgebra Algebra.TensorProduct.rightAlgebra

abbrev Special (F C : Type) [Field F] [CommRing C] [Algebra F⟦X⟧ C] := F ⊗[F⟦X⟧] C

theorem special_square (F C : Type) [Field F] [CommRing C] [Algebra F⟦X⟧ C] :
    IsPullback (base C (Special F C)) (base F (Special F C)) (base F⟦X⟧ C) (origin F) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct F⟦X⟧ F C)).flip

end
end ConjectureE.Disc
