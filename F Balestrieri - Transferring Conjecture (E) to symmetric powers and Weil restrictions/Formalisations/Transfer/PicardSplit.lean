import Transfer.PicardAlgebraic

/-! # The splitting of a Galois tensor product over a larger field -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.CyclicDetection
open SheafLift SheafLift.Cyclic Infinitesimal Brauer ProjectiveWeil WeilEvaluation
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] field_etale inverse_left inverse_additive Weil.projection_lfp

variable {k E F : Type} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]

/-- Interpolation at a finite family of distinct characters. -/
theorem pi_surjective {A I : Type} [CommRing A] [Algebra F A] [Fintype I]
    (e : I → A →ₐ[F] F) (he : Function.Injective e) :
    Function.Surjective (Pi.algHom F (fun _ => F) e) := by
  classical
  have delta (i j : I) : ∃ t : A, e i t = 1 ∧ (i ≠ j → e j t = 0) := by
    by_cases h : i = j
    · exact ⟨1,map_one _,fun h' => (h' h).elim⟩
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (fun h' : (e i : A → F) = e j =>
      h (he (AlgHom.ext (congrFun h'))))
    refine ⟨algebraMap F A (e i x - e j x)⁻¹ * (x - algebraMap F A (e j x)),?_,fun _ => ?_⟩
    · rw [map_mul,map_sub,AlgHom.commutes,AlgHom.commutes]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hx)
    rw [map_mul,map_sub,AlgHom.commutes,AlgHom.commutes]
    exact mul_eq_zero_of_right _ (sub_self (e j x))
  choose d hd hs using delta
  intro b
  refine ⟨∑ i, algebraMap F A (b i) * ∏ j, d i j,?_⟩
  ext i
  change e i _ = b i
  rw [map_sum,Finset.sum_eq_single i]
  · simp only [map_mul,map_prod,AlgHom.commutes,hd,Finset.prod_const_one,mul_one]
    rfl
  · intro j _ h
    rw [map_mul,map_prod,Finset.prod_eq_zero (Finset.mem_univ i) (hs j i h),mul_zero]
  · simp

variable [Module.Finite k E] [IsGalois k E]

def splitMap : F ⊗[k] E →ₐ[F] ((E →ₐ[k] F) → F) :=
  Pi.algHom F (fun _ => F) (AlgHom.liftEquiv k F E F)

theorem split_bijective : Function.Bijective (splitMap (k := k) (E := E) (F := F)) := by
  have h : Module.finrank F (F ⊗[k] E) = Module.finrank F ((E →ₐ[k] F) → F) := by
    rw [Module.finrank_baseChange,Module.finrank_pi,AlgHom.card_of_splits k E F]
    intro x
    rw [IsScalarTower.algebraMap_eq k E F,← Polynomial.map_map]
    exact (Normal.splits (inferInstance : Normal k E) x).map _
  have s := pi_surjective _ (AlgHom.liftEquiv k F E F).injective
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
    (f := splitMap.toLinearMap)).mpr s,s⟩

def split : F ⊗[k] E ≃ₐ[F] ((E →ₐ[k] F) → F) :=
  AlgEquiv.ofBijective splitMap split_bijective

theorem rho_split (a : E →ₐ[k] F) : rho split a = spec a.toRingHom := by
  unfold rho summand splitStructure extensionStructure spec
  erw [Category.assoc,pullbackSpecIso_inv_snd,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change ((AlgHom.liftEquiv k F E F) a) (1 ⊗ₜ[k] x) = a x
  rw [AlgHom.liftEquiv_tmul,one_smul]

section
variable {X : Scheme.{0}} {p : X ⟶ space k}

/-- Keep the image on X fixed and vary its embedding of E. -/
def conjugatePoint (x : space F ⟶ scalarExtension E p)
    (hx : x ≫ extensionStructure E p = fieldExtensionMap F)
    (a : E →ₐ[k] F) : space F ⟶ scalarExtension E p :=
  pullback.lift (x ≫ extensionProjection E p) (spec a.toRingHom)
    (by
      have h : x ≫ extensionProjection E p ≫ p =
          x ≫ extensionStructure E p ≫ fieldExtensionMap E :=
        congrArg (x ≫ ·) pullback.condition
      rw [Category.assoc,h,← Category.assoc,hx,spec_over]
      exact (spec_comp (algebraMap k E) (algebraMap E F)).trans
        (congrArg spec (IsScalarTower.algebraMap_eq k E F).symm))

omit [Module.Finite k E] [IsGalois k E] in
theorem conjugatePoint_fst (x : space F ⟶ scalarExtension E p)
    (hx : x ≫ extensionStructure E p = fieldExtensionMap F)
    (a : E →ₐ[k] F) : conjugatePoint x hx a ≫ extensionProjection E p =
      x ≫ extensionProjection E p := pullback.lift_fst ..

theorem conjugatePoint_snd (x : space F ⟶ scalarExtension E p)
    (hx : x ≫ extensionStructure E p = fieldExtensionMap F)
    (a : E →ₐ[k] F) : conjugatePoint x hx a ≫ extensionStructure E p =
      rho split a := (pullback.lift_snd ..).trans (rho_split a).symm

omit [Module.Finite k E] [IsGalois k E] in
theorem conjugatePoint_id (x : space F ⟶ scalarExtension E p)
    (hx : x ≫ extensionStructure E p = fieldExtensionMap F) :
    conjugatePoint x hx (IsScalarTower.toAlgHom k E F) = x := by
  apply pullback.hom_ext
  · exact conjugatePoint_fst x hx _
  · exact (pullback.lift_snd ..).trans hx.symm

omit [Module.Finite k E] [IsGalois k E] in
theorem on_base (x : space F ⟶ scalarExtension E p)
    (hx : x ≫ extensionStructure E p = fieldExtensionMap F) :
    (x ≫ extensionProjection E p) ≫ p = fieldExtensionMap F := by
  have h : extensionProjection E p ≫ p =
      extensionStructure E p ≫ fieldExtensionMap E := pullback.condition
  rw [Category.assoc,h,← Category.assoc,hx]
  exact (spec_comp (algebraMap k E) (algebraMap E F)).trans
    (congrArg spec (IsScalarTower.algebraMap_eq k E F).symm)

end
end
end ConjectureE.Transfer.CyclicDetection
