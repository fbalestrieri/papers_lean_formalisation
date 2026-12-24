import ConjectureE.CurveMap.GenericDegree
import ConjectureE.Core.NormalizationDescent

/-! # Finite birational maps to normal varieties -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ChowFiniteOrder
namespace ConjectureE.CurveMap
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {X Y Z T : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  [IsIntegral Z] [IsIntegral T]

theorem iso_of_surjective_pull (f : X ⟶ Y) [IsDominant f] [IsIntegralHom f]
    (hy : NormalStalks Y) (h : Function.Surjective (pull f)) : IsIso f := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := .isomorphisms _) (f := f)
  intro y
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : Y.Opens) from trivial)
  refine ⟨U,hx,(isIso_morphismRestrict_iff_isIso_app _ hu).mpr
    ((ConcreteCategory.isIso_iff_bijective _).mpr ?_)⟩
  haveI : Nonempty U := ⟨y,hx⟩
  haveI : Nonempty (f ⁻¹ᵁ U) := by
    refine ⟨genericPoint X,show f (genericPoint X) ∈ U from ?_⟩
    rw [generic_image f]
    exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr ⟨y,trivial,hx⟩
  let A := Γ(Y,U)
  let B := Γ(X,f ⁻¹ᵁ U)
  let K := Y.functionField
  let L := X.functionField
  haveI := hy.affine _ hu
  haveI := functionField_isFractionRing_of_isAffineOpen Y U hu
  letI : Algebra A B := (f.app U).hom.toAlgebra
  let e := RingEquiv.ofBijective (pull f) ⟨(pull f).injective,h⟩
  let i : B →ₐ[A] K := ⟨e.symm.toRingHom.comp (algebraMap B L),fun a => by
    change e.symm (algebraMap B L (f.app U a)) = _
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    exact (pull_section f U a).symm⟩
  have hi : Function.Injective i := e.symm.injective.comp (X.germToFunctionField_injective _)
  constructor
  · intro a b hab
    apply IsFractionRing.injective A K
    rw [← i.commutes,← i.commutes]
    exact congrArg i hab
  · intro b
    have hb : _root_.IsIntegral A (b : B) := f.isIntegral_app U hu b
    obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hb.map i)
    exact ⟨a,hi ((i.commutes a).trans ha)⟩

theorem iso_of_genericDegree_one (f : X ⟶ Y) [IsDominant f] [IsIntegralHom f]
    (hy : NormalStalks Y) (h : genericDegree f = 1) : IsIso f := by
  letI := (pull f).toAlgebra
  exact iso_of_surjective_pull f hy
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).surjective

theorem generic_sole (f : X ⟶ Y) [IsDominant f] [LocallyQuasiFinite f]
    {x : X} (hx : f x = genericPoint Y) : x = genericPoint X := by
  let y := IsLocalRing.closedPoint Y.functionField
  obtain ⟨z,hz,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
    (g := genericMorphism Y) x y (hx.trans Scheme.fromSpecStalk_closedPoint.symm)
  let e := (generic_square f).isoPullback
  have he : e.inv ≫ genericMorphism X = pullback.fst f (genericMorphism Y) := by
    exact (Iso.inv_comp_eq e).mpr (generic_square f).isoPullback_hom_fst.symm
  rw [← hz,← he,Scheme.Hom.comp_apply,
    @Subsingleton.elim (PrimeSpectrum X.functionField) inferInstance (e.inv z) (IsLocalRing.closedPoint X.functionField)]
  exact Scheme.fromSpecStalk_closedPoint

theorem dominant_left (i : Z ⟶ X) (f : X ⟶ Y) [IsDominant f] [LocallyQuasiFinite f]
    [IsDominant (i ≫ f)] : IsDominant i := by
  have h : i (genericPoint Z) = genericPoint X := generic_sole f (generic_image (i ≫ f))
  constructor
  intro x
  exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range.mpr ⟨_,h⟩))
    ((genericPoint_spec X).def.symm ▸ (Set.mem_univ x) : x ∈ closure {genericPoint X})

theorem degree_of_generic_section (f : X ⟶ Y) [IsDominant f] [IsFinite f]
    (s : Spec Y.functionField ⟶ X) (hs : s ≫ f = genericMorphism Y) : genericDegree f = 1 := by
  let h := generic_square f
  let v := h.lift s (𝟙 _) (hs.trans (Category.id_comp _).symm)
  haveI : IsFinite (genericMap f) := MorphismProperty.of_isPullback h ‹IsFinite f›
  haveI := CoverDescent.integral_section (genericMap f) v (h.lift_snd ..)
  rw [← genericDegree_eq f (IsLocalRing.closedPoint Y.functionField),
    Scheme.Hom.finrank_eq_one_of_isIso]
  rfl

theorem iso_of_generic_section (f : X ⟶ Y) [IsDominant f] [IsFinite f]
    (hy : NormalStalks Y) (s : Spec Y.functionField ⟶ X)
    (hs : s ≫ f = genericMorphism Y) : IsIso f :=
  iso_of_genericDegree_one f hy (degree_of_generic_section f s hs)

end
end ConjectureE.CurveMap
