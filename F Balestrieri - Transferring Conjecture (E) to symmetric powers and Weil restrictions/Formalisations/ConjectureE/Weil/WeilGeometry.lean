import ConjectureE.Weil.WeilTransfer
import ConjectureEGeometry.AuxiliaryProductGeometry

/-! # Smoothness and geometric integrality of Weil restriction

After extending scalars to an algebraic closure, use the product of
conjugates. Descent of geometric integrality only needs surjectivity.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ZeroCycles ProjectiveWeil AuxiliaryProduct
namespace ConjectureE.Weil
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

local instance : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{0}) IsIntegral :=
  ⟨fun e h => @IsIntegral.of_isIso _ _ h e.hom _⟩

theorem integral_descends {X Y T : Scheme.{0}} (f : X ⟶ Y) (g : T ⟶ Y) [Surjective g]
    [GeometricallyIntegral (pullback.snd f g)] : GeometricallyIntegral f := by
  constructor
  apply (geometrically_iff_of_isClosedUnderIsomorphisms (P := IsIntegral)).mpr
  intro F _ t
  obtain ⟨x,_⟩ := (pullback.snd g t).surjective (IsLocalRing.closedPoint F)
  let E := (pullback g t).residueField x
  let z := (pullback g t).fromSpecResidueField x
  let a := z ≫ pullback.fst g t
  let b := z ≫ pullback.snd g t
  have eq : a ≫ g = b ≫ t := by simp only [a,b,Category.assoc,pullback.condition]
  haveI : IsIntegral (pullback (pullback.snd f g) a) := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := pullback.snd f g)) E a
  have S := (IsPullback.of_hasPullback (pullback.snd f g) a).paste_horiz
    (IsPullback.of_hasPullback f g)
  haveI : IsIntegral (pullback f (b ≫ t)) := by
    rw [← eq]
    exact IsIntegral.of_isIso S.isoPullback.hom
  have S' := (IsPullback.of_hasPullback (pullback.snd f t) b).paste_horiz
    (IsPullback.of_hasPullback f t)
  haveI : IsIntegral (pullback (pullback.snd f t) b) := IsIntegral.of_isIso S'.isoPullback.inv
  haveI : Surjective b := ⟨fun y => ⟨IsLocalRing.closedPoint E, Subsingleton.elim _ y⟩⟩
  exact integral_of_flat_surjective (pullback.fst (pullback.snd f t) b)

local instance : MorphismProperty.IsMultiplicative (@Smooth : MorphismProperty Scheme.{0}) where
  id_mem S := inferInstanceAs (Smooth (𝟙 S))

variable {Y : Scheme.{0}} {n : ℕ} (B : Fin n → Over Y)

def productCone : Fan B := Fan.mk (product B) (AuxiliaryProduct.projection B)

def productConeLimit : IsLimit (productCone B) :=
  Fan.IsLimit.mk _ (fun s => AuxiliaryProduct.lift B s.proj)
    (fun s i => lift_projection B s.proj i)
    (fun s f hf => AuxiliaryProduct.hom_ext B f _ fun i =>
      (hf i).trans (lift_projection B s.proj i).symm)

theorem product_geometry (c : Fan B) (hc : IsLimit c)
    (hs : ∀ i, Smooth (B i).hom) (hi : ∀ i, GeometricallyIntegral (B i).hom) :
    Smooth c.pt.hom ∧ GeometricallyIntegral c.pt.hom := by
  let e := hc.conePointUniqueUpToIso (productConeLimit B)
  haveI : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget Y).map e.hom))
  have H (P : MorphismProperty Scheme.{0}) [P.RespectsIso] (h : P (product B).hom) :
      P c.pt.hom := by
    have H' := (P.cancel_left_of_respectsIso e.hom.left (product B).hom).mpr h
    exact (Over.w e.hom) ▸ H'
  exact ⟨H (@Smooth) (property_product _ B hs),
    H (@GeometricallyIntegral) (product_geometricallyIntegral B hs hi)⟩

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K ι σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
    {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]
    [Smooth p] [GeometricallyIntegral p]

theorem geometry :
    Smooth (structureMap b p (i := j)) ∧ GeometricallyIntegral (structureMap b p (i := j)) := by
  let L := AlgebraicClosure k
  letI : Module.Finite k K := Module.Finite.of_basis b
  letI : CharZero K := charZero_of_injective_ringHom (algebraMap k K).injective
  obtain ⟨m,⟨idx⟩⟩ := Finite.exists_equiv_fin (Localization.Factor k L K)
  let e := (splitting (k := k) (K := K) (L := L)).trans
    (AlgEquiv.piCongrLeft' L (fun _ => L) idx)
  let W := structureMap b p (i := j)
  let f := fieldExtensionMap (K := k) L
  haveI : Surjective f := ⟨fun x => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  obtain ⟨hs,hi⟩ := product_geometry (fun i : Fin m => Over.mk (conjugate e p i)) _
    (productLimit e p b (i := j))
    (fun _ => inferInstanceAs (Smooth (pullback.snd p _)))
    (fun _ => inferInstanceAs (GeometricallyIntegral (pullback.snd p _)))
  let P : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hf : P f := ⟨⟨inferInstance,inferInstance⟩,inferInstanceAs (QuasiCompact (Spec.map _))⟩
  haveI : GeometricallyIntegral (pullback.snd W f) := hi
  exact ⟨MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Smooth) (Q := P)
    (f := W) hf hs, integral_descends W f⟩

end
end ConjectureE.Weil
