import ConjectureE.GeometricCohomology.Jets.ProjectivePoints

/-! # Closed immersions induce closed embeddings on complex points -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
namespace Analytification
variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open CategoryTheory.Limits

variable {P Q : CommRingCat.{0}}

theorem affine_eval_embedding : IsEmbedding (@evaluator P) := by
  refine ⟨⟨rfl⟩,fun x y h => ?_⟩
  exact CommRingCat.hom_ext (RingHom.ext fun a => congrFun h a)

def affineMap (f : P ⟶ Q) (x : AffinePoints Q) : AffinePoints P :=
  f ≫ (show Q ⟶ CField from x)

theorem affineMap_eval (f : P ⟶ Q) (x : AffinePoints Q) (a : P) :
    evaluator (affineMap f x) a = evaluator x (f.hom a) := rfl

theorem affineMap_embedding (f : P ⟶ Q) (hf : Function.Surjective f.hom) :
    IsEmbedding (affineMap f) := by
  let g (x : P → ℂ) : Q → ℂ := x ∘ Function.surjInv hf
  let h (x : Q → ℂ) : P → ℂ := x ∘ f.hom
  have hh : IsEmbedding h := by
    refine IsEmbedding.of_leftInverse (f := g) ?_
      (continuous_pi fun i => continuous_apply _) (continuous_pi fun i => continuous_apply _)
    intro x
    exact funext fun i => congrArg x (Function.surjInv_eq hf i)
  have hc : Continuous (affineMap f) := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun i => continuous_value (f.hom i)
  exact IsEmbedding.of_comp hc affine_eval_embedding.continuous
    (hh.comp affine_eval_embedding)

theorem affineMap_closed (f : P ⟶ Q) (hf : Function.Surjective f.hom) :
    IsClosedEmbedding (affineMap f) := by
  refine ⟨affineMap_embedding f hf,?_⟩
  have he : Set.range (affineMap f) =
      ⋂ a : RingHom.ker f.hom, {x | evaluator x a.val = 0} := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨y,rfl⟩ a
      change evaluator (affineMap f y) a.val = 0
      rw [affineMap_eval,show f.hom _ = 0 from a.property]
      exact map_zero (ring y)
    · intro h
      have hk : RingHom.ker f.hom ≤ RingHom.ker (ring x) := fun b hb => h ⟨b,hb⟩
      let g := f.hom.liftOfSurjective hf (C := ℂ) ⟨ring x,hk⟩
      exact ⟨CommRingCat.ofHom g,CommRingCat.hom_ext (RingHom.liftOfSurjective_comp ..)⟩
  rw [he]
  exact isClosed_iInter fun a => isClosed_eq (continuous_value _) continuous_const

theorem closed_preimage (i : Y ⟶ X) [IsClosedImmersion i] (j : Spec P ⟶ X)
    {Z : Set (Points Y)} (hZ : IsClosed Z) :
    IsClosed (ComplexPoints.chart j ⁻¹' (ComplexPoints.map i '' Z)) := by
  let W := pullback i j
  let a := W.isoSpec.inv ≫ pullback.fst i j
  let b := W.isoSpec.inv ≫ pullback.snd i j
  let f := Spec.preimage b
  have hf : Spec.map f = b := Spec.map_preimage _
  have h : IsClosedEmbedding (affineMap f) := affineMap_closed _ (Disc.spec_surjective b)
  have he : ComplexPoints.chart j ⁻¹' (ComplexPoints.map i '' Z) =
      affineMap f '' (ComplexPoints.chart a ⁻¹' Z) := by
    ext x
    constructor
    · rintro ⟨y,hy,hy'⟩
      let g : Spec CField ⟶ W := pullback.lift y (Spec.map x) hy'
      let z := Spec.preimage (g ≫ W.isoSpec.hom)
      have hz : Spec.map z ≫ W.isoSpec.inv = g := by
        rw [show Spec.map z = _ from Spec.map_preimage _,Category.assoc,Iso.hom_inv_id,
          Category.comp_id]
      refine ⟨z,?_,?_⟩
      · change (Spec.map z ≫ W.isoSpec.inv ≫ pullback.fst i j) ∈ Z
        rwa [← Category.assoc,hz,pullback.lift_fst]
      · apply Spec.map_injective
        change Spec.map (f ≫ z) = _
        rw [Spec.map_comp,hf,show b = _ from rfl,← Category.assoc,hz,pullback.lift_snd]
    · rintro ⟨z,hz,rfl⟩
      refine ⟨ComplexPoints.chart a z,hz,?_⟩
      change (Spec.map z ≫ W.isoSpec.inv ≫ pullback.fst i j) ≫ i = Spec.map (f ≫ _) ≫ j
      rw [Spec.map_comp,hf,show b = _ from rfl,Category.assoc,Category.assoc,Category.assoc,
        Category.assoc,pullback.condition]
  rw [he]
  exact h.isClosedMap _ (hZ.preimage (continuous_chart a))

theorem closed_embedding (i : Y ⟶ X) [IsClosedImmersion i] :
    IsClosedEmbedding (ComplexPoints.map i) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (ComplexPoints.map i).continuous
    (fun _ _ h => (cancel_mono i).mp h) ?_
  intro Z hZ
  rw [← isOpen_compl_iff]
  apply open_chart_iff.mpr
  intro P j
  rw [Set.preimage_compl]
  exact (closed_preimage i j hZ).isOpen_compl

variable {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    (i : Y ⟶ X) (hi : i ≫ p = q)

def overMap (y : Pt q) : Pt p :=
  ⟨morphism y ≫ i,by
    change (morphism y ≫ i) ≫ p = _
    rw [Category.assoc,hi]
    exact y.property⟩

theorem overMap_continuous : Continuous (overMap i hi) :=
  ((ComplexPoints.map i).continuous.comp continuous_subtype_val).subtype_mk _

theorem overMap_range :
    Set.range (overMap i hi) = Subtype.val ⁻¹' Set.range (ComplexPoints.map i) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  · rintro ⟨y,hy⟩
    refine ⟨⟨y,?_⟩,Subtype.ext hy⟩
    change (show Spec CField ⟶ Y from y) ≫ q = _
    rw [← hi,← Category.assoc]
    exact (congrArg (fun z : Spec CField ⟶ X => z ≫ p) hy).trans x.property

theorem closed_embedding_over [IsClosedImmersion i] :
    IsClosedEmbedding (overMap i hi) := by
  have H := closed_embedding i
  refine ⟨IsEmbedding.of_comp (overMap_continuous i hi) continuous_subtype_val
    (H.isEmbedding.comp IsEmbedding.subtypeVal),?_⟩
  rw [overMap_range]
  exact H.isClosed_range.preimage continuous_subtype_val

theorem open_embedding_over [IsOpenImmersion i] :
    IsOpenEmbedding (overMap i hi) := by
  have H := open_embedding i
  refine ⟨IsEmbedding.of_comp (overMap_continuous i hi) continuous_subtype_val
    (H.isEmbedding.comp IsEmbedding.subtypeVal),?_⟩
  rw [overMap_range]
  exact H.isOpen_range.preimage continuous_subtype_val

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
