import ConjectureE.CurveMap.FiniteNormalization

/-! # Finiteness of relative normalization in positive relative dimension -/

open CategoryTheory AlgebraicGeometry ConjectureEGeometry
open scoped nonZeroDivisors TensorProduct
namespace ConjectureE.CurveMap
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000

/-- A closed point in the generic fibre gives a finite field extension.
On integral elements in the source domain it loses no information. -/
theorem finite_integral_part (k A B C : Type) [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [Algebra A B] [CommRing C] [IsDomain C]
    [Algebra A C] [Algebra.FiniteType A C] (j : B →ₐ[A] C)
    (hi : Function.Injective (algebraMap A C)) :
    Module.Finite A (integralClosure A B) := by
  let K := FractionRing A
  let H := FractionRing C
  haveI : FaithfulSMul A H := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
    rw [IsScalarTower.algebraMap_eq A C H]
    exact (IsFractionRing.injective C H).comp hi)
  letI : Algebra K H := FractionRing.liftAlgebra A H
  let D := K ⊗[A] C
  let u : D →ₐ[K] H := Algebra.TensorProduct.lift (Algebra.ofId K H)
    (IsScalarTower.toAlgHom A C H) (fun _ _ => Commute.all _ _)
  haveI : Nontrivial D := u.toRingHom.domain_nontrivial
  obtain ⟨I,hI⟩ := Ideal.exists_maximal D
  let F := D ⧸ I
  letI := Ideal.Quotient.field I
  haveI : Module.Finite K F := finite_of_finite_type_of_isJacobsonRing K F
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI := finite_integralClosure k A K F
  let g : B →ₐ[A] F := ((Ideal.Quotient.mkₐ K I).restrictScalars A).comp
    (Algebra.TensorProduct.includeRight.comp j)
  refine Module.Finite.of_injective g.mapIntegralClosure.toLinearMap ?_
  intro a b hab
  have h : g (a.val - b.val) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hab)
  apply Subtype.ext
  by_contra e
  have t : _root_.IsIntegral A (a.val - b.val) :=
    (show _root_.IsIntegral A a.val from a.property).sub b.property
  obtain ⟨d,hd,z,hz⟩ := t.isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr e))
  apply hd
  apply IsFractionRing.injective A K
  apply (algebraMap K F).injective
  rw [← IsScalarTower.algebraMap_apply,← g.commutes,hz,map_mul,h,zero_mul,map_zero,map_zero]

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f] {k : Type} [Field k] [CharZero k]
  (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]

include p in
theorem finite_type_chart (U : Y.Opens) (aff : IsAffineOpen U) [Nonempty U] :
    letI := (f.app U).hom.toAlgebra
    Module.Finite Γ(Y,U) (integralClosure Γ(Y,U) Γ(X, f ⁻¹ᵁ U)) := by
  let K := Y.functionField
  let A := Γ(Y,U)
  let B := Γ(X, f ⁻¹ᵁ U)
  haveI : Nonempty (f ⁻¹ᵁ U) := by
    refine ⟨genericPoint X, show f (genericPoint X) ∈ U from ?_⟩
    rw [generic_image f]
    exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  let c := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE (⊤ : (Spec (.of k)).Opens) U (by simp)
  letI : Algebra k A := c.hom.toAlgebra
  haveI : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp <|
    (p.finiteType_appLE (isAffineOpen_top _) aff (by simp)).comp
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of k)).inv).2)
  obtain ⟨x⟩ := ‹Nonempty (f ⁻¹ᵁ U)›
  obtain ⟨_,⟨V,hV,rfl⟩,hx,he⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    x.property (f ⁻¹ᵁ U).isOpen
  haveI : Nonempty V := ⟨x.val,hx⟩
  let C := Γ(X,V)
  letI : Algebra A B := (f.app U).hom.toAlgebra
  letI : Algebra A C := (f.appLE U V he).hom.toAlgebra
  haveI : Algebra.FiniteType A C := f.finiteType_appLE aff hV he
  let j : B →ₐ[A] C := ⟨(X.presheaf.map (homOfLE (show V ≤ f ⁻¹ᵁ U from he)).op).hom,
    fun _ => rfl⟩
  have hj : Function.Injective j := map_injective_of_isIntegral X (homOfLE
    (show V ≤ f ⁻¹ᵁ U from he))
  haveI := functionField_isFractionRing_of_isAffineOpen Y U aff
  refine finite_integral_part k A B C j ?_
  intro a b hab
  rw [← j.commutes,← j.commutes] at hab
  apply IsFractionRing.injective A K
  apply (pull f).injective
  rw [pull_section f U,pull_section f U]
  exact congrArg (algebraMap B X.functionField) (hj hab)

include p in
/-- For an integral variety mapping dominantly to another variety,
its relative normalization is finite even when the fibres have positive dimension. -/
theorem finite_type_normalization [QuasiCompact f] [QuasiSeparated f] :
    IsFinite f.fromNormalization := by
  constructor
  intro U aff
  change (f.fromNormalization.app U).hom.Finite
  by_cases ne : Nonempty U
  · letI := ne
    letI := (f.app U).hom.toAlgebra
    rw [f.fromNormalization_app aff, CommRingCat.hom_comp]
    exact (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (f.normalizationObjIso aff).inv).2).comp
      (RingHom.finite_algebraMap.mpr (finite_type_chart f p U aff))
  · have eq : U = ⊥ := by ext x; exact ⟨fun hx => (ne ⟨x,hx⟩).elim,False.elim⟩
    subst U
    apply RingHom.Finite.of_surjective
    haveI : Subsingleton Γ(f.normalization, f.fromNormalization ⁻¹ᵁ ⊥) := by
      rw [Scheme.Hom.preimage_bot]
      infer_instance
    exact fun y => ⟨0,Subsingleton.elim _ _⟩

end
end ConjectureE.CurveMap
