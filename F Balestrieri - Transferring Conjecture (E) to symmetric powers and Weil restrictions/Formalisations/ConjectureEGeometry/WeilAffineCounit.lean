import ConjectureEGeometry.WeilLocalization

/-! # Naturality of the scheme-valued evaluation on affine Weil charts -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureEGeometry.WeilAffine
noncomputable section
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {ι : Type u} [Fintype ι] (b : Module.Basis ι k K)
  {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

abbrev scalarMap (R : Type u) [CommRing R] [Algebra k R] :=
  Spec.map (CommRingCat.ofHom (algebraMap k R))

def tensorSchemeIso (R : Type u) [CommRing R] [Algebra k R] :
    Spec (.of (K ⊗[k] R)) ≅ pullback (scalarMap (k := k) R) (scalarMap (k := k) K) :=
  (pullbackSpecIso k K R).symm ≪≫ (pullbackSymmetry _ _).symm

@[reassoc] theorem tensorSchemeIso_fst :
    (tensorSchemeIso (k := k) (K := K) R).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom) := by
  dsimp only [tensorSchemeIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, pullbackSymmetry_inv_comp_fst, pullbackSpecIso_inv_snd]
  rfl

@[reassoc] theorem tensorSchemeIso_snd :
    (tensorSchemeIso (k := k) (K := K) R).hom ≫ pullback.snd _ _ = scalarMap (k := K) (K ⊗[k] R) := by
  dsimp only [tensorSchemeIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, pullbackSymmetry_inv_comp_snd, pullbackSpecIso_inv_fst']

private theorem specMap_over (f : R →ₐ[k] S) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ scalarMap (k := k) R = scalarMap (k := k) S := by
  unfold scalarMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext f.comp_algebraMap)

def changeTest (f : R →ₐ[k] S) :
    pullback (scalarMap (k := k) S) (scalarMap (k := k) K) ⟶
      pullback (scalarMap (k := k) R) (scalarMap (k := k) K) :=
  pullback.lift (pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom f.toRingHom)) (pullback.snd _ _)
    (by rw [Category.assoc, specMap_over, pullback.condition])

@[reassoc] theorem changeTest_tensor (f : R →ₐ[k] S) :
    (tensorSchemeIso (K := K) S).hom ≫ changeTest (K := K) f =
      Spec.map (CommRingCat.ofHom (changeAlgebra (K := K) f).toRingHom) ≫ (tensorSchemeIso (K := K) R).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, changeTest, pullback.lift_fst, tensorSchemeIso_fst_assoc,
      Category.assoc, tensorSchemeIso_fst, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun s => (changeAlgebra_tmul f 1 s).symm
  · rw [Category.assoc, changeTest, pullback.lift_snd, tensorSchemeIso_snd, Category.assoc, tensorSchemeIso_snd, specMap_over]

@[reassoc] theorem evaluation_natural (f : A →ₐ[K] B) :
    changeTest (K := K) (restrictionMap b f) ≫ schemeEvaluation b A =
      schemeEvaluation b B ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
  let e (D : Type u) [CommRing D] [Algebra K D] := tensorSchemeIso (k := k) (K := K) (affineRing b D)
  have he (D : Type u) [CommRing D] [Algebra K D] :
      (e D).hom ≫ schemeEvaluation b D = Spec.map (CommRingCat.ofHom (universalValue b D).toRingHom) := by
    change (e D).hom ≫ ((pullbackSymmetry _ _).hom ≫ (pullbackSpecIso _ _ _).hom ≫ _) = _
    dsimp only [e,tensorSchemeIso,Iso.trans_hom,Iso.symm_hom]
    simp
    rfl
  rw [← cancel_epi (e B).hom]
  have nat := changeTest_tensor (K := K) (restrictionMap b f)
  change (e B).hom ≫ changeTest _ ≫ _ = (e B).hom ≫ schemeEvaluation b B ≫ _
  rw [← Category.assoc, nat, Category.assoc, show (tensorSchemeIso (k := k) (K := K) (affineRing b A)).hom = (e A).hom from rfl,
    he, ← Category.assoc, he, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (DFunLike.congr_fun (affinePoints_natural b A (AlgHom.id _ _) (restrictionMap b f)) a).symm.trans
    (DFunLike.congr_fun ((affinePoints b A).apply_symm_apply ((universalValue b B).comp f)) a)

end
end ConjectureEGeometry.WeilAffine
