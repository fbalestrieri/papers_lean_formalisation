import ConjectureEGeometry.BrauerFiniteFlatNorm
import Mathlib.RingTheory.TotallySplit

/-! # Étale-local splitting for the direct image

Each point of an étale test scheme has an étale neighborhood where a finite
étale morphism becomes a disjoint union of copies of the neighborhood.
The argument uses the faithfully flat étale splitting algebra of a finite
free algebra and transports its tensor-product presentation back to schemes.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Etale f]

/-- A trivialization of the finite cover on a single étale test scheme.
Every summand is identified with the test by the projection. -/
structure SplitEtaleChart (W : Y.Etale) where
  rank : ℕ
  iso : (∐ fun _ : ULift.{u} (Fin rank) => W.left) ≅ pullback W.hom f
  sheet : ∀ j, Sigma.ι _ j ≫ iso.hom ≫ pullback.fst W.hom f = 𝟙 _

private theorem affine_split_chart (U : Y.Etale) (hU : freeChart f U) (x : U.left) :
    ∃ (W : Y.Etale) (g : W ⟶ U) (y : W.left), Etale g.left ∧ g.left y = x ∧ Nonempty (SplitEtaleChart f W) := by
  let P := pullback U.hom f
  let t := pullback.fst U.hom f
  haveI : IsAffine U.left := hU.1
  haveI : IsAffine ((𝟭 Scheme).obj U.left) := hU.1
  letI : IsFinite t := MorphismProperty.pullback_fst _ _ inferInstance
  letI : Etale t := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsAffine P := isAffine_of_isAffineHom t
  let R := Γ(U.left, ⊤)
  let B := Γ(P, ⊤)
  letI : Algebra R B := t.appTop.hom.toAlgebra
  letI : Module.Free R B := hU.2.2
  letI : Module.Finite R B := hU.2.1
  letI : Algebra.Etale R B := HasRingHomProperty.appTop (P := @Etale) _ (inferInstance : Etale t)
  obtain ⟨H, ringH, algH, flatH, finiteH, etaleH, split⟩ :=
    Algebra.IsFiniteSplit.exists_tensorProduct_of_etale (R := R) (S := B) (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := B))
  obtain ⟨n, ⟨e0⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun H (H ⊗[R] B)
  let e := e0.trans (AlgEquiv.piCongrLeft' _ _ (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm)
  let eB := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  let D := Spec (.of <| H ⊗[R] B)
  let c := Spec.map (CommRingCat.ofHom (algebraMap R H))
  let g := c ≫ U.left.isoSpec.inv
  haveI : Etale c := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr etaleH)
  haveI : Etale g := inferInstanceAs (Etale (c ≫ U.left.isoSpec.inv))
  let W : Y.Etale := MorphismProperty.Over.mk ⊤ (g ≫ U.hom) inferInstance
  have sur : Function.Surjective c := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := H)
  obtain ⟨y, hy⟩ := sur (U.left.isoSpec.hom x)
  have hy' : g y = x := (congrArg (U.left.isoSpec.inv ·) hy).trans (congr($(U.left.isoSpec.hom_inv_id) x))
  let l := Spec.map (CommRingCat.ofHom (algebraMap H (H ⊗[R] B)))
  let r := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := B)).toRingHom)
  have sq : IsPullback l r c (Spec.map t.appTop) := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R H B)
  have sq' : IsPullback l (r ≫ P.isoSpec.inv) g t := sq.of_iso (Iso.refl _) (Iso.refl _) P.isoSpec.symm U.left.isoSpec.symm
    (by simp) (by simp) (by simp [g]) (by rw [← cancel_epi P.isoSpec.hom, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc]; simp)
  let sq'' := sq'.flip.paste_horiz (IsPullback.of_hasPullback U.hom f).flip
  let eD : D ≅ pullback W.hom f := sq''.flip.isoPullback
  let eSigma := asIso (sigmaSpec fun _ : ULift.{u} (Fin n) => CommRingCat.of H)
  let i : (∐ fun _ : ULift.{u} (Fin n) => W.left) ≅ pullback W.hom f := eSigma ≪≫ eB ≪≫ eD
  let wToU : W ⟶ U := MorphismProperty.Over.homMk g rfl
  refine ⟨W, wToU, y, (inferInstance : Etale g), hy', ⟨⟨n, i, ?_⟩⟩⟩
  intro j
  change Sigma.ι (fun _ : ULift.{u} (Fin n) => Spec (.of H)) j ≫ (sigmaSpec (fun _ : ULift.{u} (Fin n) => CommRingCat.of H) ≫ eB.hom ≫ eD.hom) ≫ pullback.fst W.hom f = 𝟙 (Spec (.of H))
  have fac : eD.hom ≫ pullback.fst W.hom f = l := sq''.flip.isoPullback_hom_fst
  rw [Category.assoc, Category.assoc, fac]
  change Sigma.ι (fun _ : ULift.{u} (Fin n) => Spec (.of H)) j ≫ sigmaSpec (fun _ : ULift.{u} (Fin n) => CommRingCat.of H) ≫ Spec.map _ ≫ Spec.map _ = 𝟙 (Spec (.of H))
  rw [ι_sigmaSpec_assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  ext z
  exact congrFun (e.commutes z) j

/-- Every point of every étale test can be covered in the small étale site
by a test where the finite morphism is a disjoint union of copies of the base. -/
theorem exists_splitEtaleChart (U : Y.Etale) (x : U.left) :
    ∃ (W : Y.Etale) (g : W ⟶ U) (y : W.left), Etale g.left ∧ g.left y = x ∧ Nonempty (SplitEtaleChart f W) := by
  obtain ⟨T, a, t, ht, ha, htx⟩ := freeChart_neighborhood f U x
  obtain ⟨W, b, y, hb, hy, split⟩ := affine_split_chart f T ht t
  exact ⟨W, b ≫ a, y, inferInstanceAs (Etale (b.left ≫ a.left)), (congrArg (a.left ·) hy).trans htx, split⟩
end
end ConjectureEGeometry.EtaleBrauer
