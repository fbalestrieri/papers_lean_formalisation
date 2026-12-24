import Transfer.BrauerCyclicTrace
import ConjectureE.Weil.SplitTransfer

/-! # Evaluation of a Brauer trace after a splitting extension -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.CyclicDetection
open SheafLift Infinitesimal Brauer ProjectiveWeil WeilEvaluation
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] Weil.projection_lfp

variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Module.Finite k E]
    [Algebra k F] {I : Type} [Fintype I] {X : Scheme.{0}}

/-- Every point over a splitting field sees the corestriction
as the sum of evaluations at its lifts indexed by the embeddings. -/
theorem split_trace (p : X ⟶ space k) (x : space F ⟶ X)
    (hx : x ≫ p = fieldExtensionMap F) (e : F ⊗[k] E ≃ₐ[F] (I → F))
    (y : I → (space F ⟶ scalarExtension E p))
    (hy : ∀ i, y i ≫ extensionProjection E p = x)
    (hs : ∀ i, y i ≫ extensionStructure E p = rho e i)
    (b : Brauer (scalarExtension E p)) :
    brauerPullback x (finiteFlatBrauerTrace (extensionProjection E p) b) =
      ∑ i, brauerPullback (y i) b := by
  let t := 𝟙 (space F)
  let q := t ≫ fieldExtensionMap (K := k) F
  have he : x ≫ p = q := hx.trans (Category.id_comp _).symm
  let u := relativeMap E p x he
  let v := extensionProjection E q
  let j := ProjectiveWeil.component e t
  have hv (i : I) : j i ≫ v = 𝟙 _ := component_projection ..
  haveI (i : I) : IsIso (j i ≫ v) := by rw [hv]; infer_instance
  have sq : IsPullback u v (extensionProjection E p) x := Weil.relative_square p q x he
  have hj (i : I) : j i ≫ u = y i := by
    apply pullback.hom_ext
    · change (_ ≫ _) ≫ extensionProjection E p = _ ≫ extensionProjection E p
      rw [Category.assoc,relativeMap_projection,← Category.assoc,hv,Category.id_comp,hy]
    · change (_ ≫ _) ≫ extensionStructure E p = _ ≫ extensionStructure E p
      rw [Category.assoc,relativeMap_structure,hs]
      exact (component_structure e t i).trans (Category.id_comp _)
  rw [finiteFlatBrauerTrace_baseChange _ sq,trace_coproduct v j (componentColimit e t)]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_congr _ _ (hv i),trace_id,← AddMonoidHom.comp_apply,← brauerPullback_comp,hj]

open SheafLift.Cyclic
attribute [local instance] field_etale

variable {B : Type} [Field B] [NumberField E] [NumberField B]
  [Algebra F B] [FiniteDimensional F B] [IsGalois F B]
  {p : X ⟶ space k} {n : ℕ} {T : (scalarExtension E p).Etale}
  {r : Label n → (T ⟶ T)}

/-- Lifts to the cyclic cover over a splitting field supply all
the evaluation data needed for the arithmetic detection argument. -/
def fibres_of_split (x : space F ⟶ X) (hx : x ≫ p = fieldExtensionMap F)
    (e : F ⊗[k] E ≃ₐ[F] (I → F)) (ι : I → E →ₐ[ℚ] B)
    (hι : ∀ i, (test F B).hom ≫ rho e i = spec (ι i).toRingHom)
    (χ : I → Gal(B/F) →* Label n)
    (y : I → (space F ⟶ scalarExtension E p))
    (hy : ∀ i, y i ≫ extensionProjection E p = x)
    (hs : ∀ i, y i ≫ extensionStructure E p = rho e i)
    (j : I → (space B ⟶ T.left))
    (hj : ∀ i, j i ≫ T.hom = (test F B).hom ≫ y i)
    (he : ∀ i g, j i ≫ (r (χ i g)).left = (onField F B g).left ≫ j i) :
    Fibres (extensionStructure E p) r ι χ x
      (finiteFlatBrauerTrace (extensionProjection E p)) where
  points := y
  lifts := j
  overPoint := hj
  scalar i := by rw [← Category.assoc,hj,Category.assoc,hs,hι]
  act := he
  transfer := split_trace p x hx e y hy hs

end
end ConjectureE.Transfer.CyclicDetection
