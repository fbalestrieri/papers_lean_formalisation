import ConjectureEGeometry.BrauerPullback

/-! # The sheaf comparisons for étale Brauer functoriality -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
universe u
noncomputable section
variable {X Y Z : Scheme.{u}}

/-- The first projection identifies étale base change by the identity with the identity. -/
def etaleBaseChangeId (X : Scheme.{u}) : etaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale :=
  NatIso.ofComponents (fun (U : X.Etale) => by
    let iso : pullback U.hom (𝟙 X) ≅ U.left := {
      hom := pullback.fst _ _
      inv := pullback.lift (𝟙 _) U.hom (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc]; erw [pullback.lift_fst]; simp
        · rw [Category.assoc]; erw [pullback.lift_snd]; simpa using pullback.condition (f := U.hom) (g := 𝟙 X)
      inv_hom_id := pullback.lift_fst _ _ _ }
    exact MorphismProperty.Over.isoMk iso (by simpa [iso] using pullback.condition (f := U.hom) (g := 𝟙 X))) (fun g => by
      apply MorphismProperty.Over.Hom.ext
      exact (etaleBaseChange_square (𝟙 X) g).w.symm)

abbrev etaleAdj (f : X ⟶ Y) := (etaleBaseChange f).sheafAdjunctionContinuous AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology

def directImageId (X : Scheme.{u}) : etaleDirectImage (𝟙 X) ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' (etaleBaseChangeId X) _ _

def directImageComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    etaleDirectImage f ⋙ etaleDirectImage g ≅ etaleDirectImage (f ≫ g) :=
  Functor.sheafPushforwardContinuousComp' (etaleBaseChangeComp f g).symm _ _ _ _

def inverseImageId (X : Scheme.{u}) : etaleInverseImage (𝟙 X) ≅ 𝟭 _ :=
  ((etaleAdj (𝟙 X)).ofNatIsoRight (directImageId X)).leftAdjointUniq Adjunction.id

def inverseImageComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    etaleInverseImage (f ≫ g) ≅ etaleInverseImage g ⋙ etaleInverseImage f :=
  (etaleAdj (f ≫ g)).leftAdjointUniq (((etaleAdj g).comp (etaleAdj f)).ofNatIsoRight (directImageComp f g))

end
end ConjectureEGeometry.EtaleBrauer
