import ConjectureE.DivisionTheory.DescentComplex

/-! # Finite Galois stages over an algebraic closure -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory.Division
open Hypersurface Infinitesimal ProjectiveSpace SheafLift
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.AffineCover
open SheafLift.Spread
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}} {R A : Type} [CommRing R] [CommRing A]
    {k E F : Type} [Field k] [Field E] [Field F] {m n r : ℕ}
local notation "pt" K:arg => Spec (CommRingCat.of K)

variable {Ω : Type} [Field Ω] [Algebra k Ω] [IsGalois k Ω]

theorem finite_stage_galois {φ : k →+* A} {t : A →+* Ω} (hf : φ.FiniteType)
    (ht : t.comp φ = algebraMap k Ω) :
    ∃ E : FiniteGaloisIntermediateField k Ω, ∀ a, t a ∈ E.toIntermediateField := by
  letI : Algebra k A := φ.toAlgebra
  haveI : Algebra.FiniteType k A := hf
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  let T := t '' (s : Set A)
  haveI : Finite T := (s.finite_toSet.image t).to_subtype
  let E := FiniteGaloisIntermediateField.adjoin k T
  refine ⟨E,fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin k (s : Set A) := by rw [hs];trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact FiniteGaloisIntermediateField.subset_adjoin k T ⟨x,hx,rfl⟩
  | algebraMap r =>
    rw [show t (algebraMap k A r) = algebraMap k Ω r from DFunLike.congr_fun ht r]
    exact E.toIntermediateField.algebraMap_mem _
  | add x y _ _ hx hy => rw [map_add]; exact E.toIntermediateField.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact E.toIntermediateField.mul_mem hx hy

theorem finite_stage_over (G : Stage (sp (algebraMap k Ω))) :
    ∃ (E : FiniteGaloisIntermediateField k Ω) (r : pt E ⟶ G.base),
      r ≫ G.down = fieldExtensionMap (K := k) E ∧
        spec E.toIntermediateField.val.toRingHom ≫ r = G.pt := by
  obtain ⟨φ,hφ⟩ := sp_surjective (G.base.isoSpec.inv ≫ G.down)
  obtain ⟨t,ht⟩ := sp_surjective (G.pt ≫ G.base.isoSpec.hom)
  have he : φ.FiniteType := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom φ)).mp
    change LocallyOfFiniteType (sp φ)
    rw [hφ]
    infer_instance
  have e : t.comp φ = algebraMap k Ω := by
    have he : sp (t.comp φ) = sp (algebraMap k Ω) := by
      rw [← sp_comp,ht,hφ,Category.assoc,Iso.hom_inv_id_assoc,G.eq]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  obtain ⟨E,hE⟩ := finite_stage_galois he e
  let u := t.codRestrict E.toIntermediateField hE
  refine ⟨E,sp u ≫ G.base.isoSpec.inv,?_,?_⟩
  · have eq : u.comp φ = algebraMap k E := by
      exact RingHom.ext fun x => Subtype.ext (DFunLike.congr_fun e x)
    rw [Category.assoc,← hφ,sp_comp,eq]
    rfl
  · change sp E.toIntermediateField.val.toRingHom ≫ _ = _
    rw [← Category.assoc,sp_comp,show E.toIntermediateField.val.toRingHom.comp u = t from rfl,ht,
      Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem finite_stage_fibre (p : X ⟶ pt k) (G : Stage (sp (algebraMap k Ω))) :
    ∃ (E : FiniteGaloisIntermediateField k Ω) (r : scalarExtension E p ⟶ pullback p G.down),
      r ≫ pullback.fst p G.down = extensionProjection E p ∧
        scalarMap p E.toIntermediateField.val ≫ r =
          liftPoint (IsPullback.of_hasPullback p (sp (algebraMap k Ω))) G := by
  obtain ⟨E,v,hv,he⟩ := finite_stage_over G
  let r := pullback.lift (extensionProjection E p) (extensionStructure E p ≫ v)
    (show extensionProjection E p ≫ p = _ ≫ G.down by rw [Category.assoc,hv]; exact pullback.condition)
  refine ⟨E,r,pullback.lift_fst ..,?_⟩
  apply pullback.hom_ext <;> unfold r
  · rw [Category.assoc,pullback.lift_fst,scalarMap_fst,liftPoint_fst]
    rfl
  · rw [Category.assoc,pullback.lift_snd,scalarMap_snd_assoc,he,liftPoint_snd]
    rfl

end
end ConjectureE.DivisionTheory.Division
