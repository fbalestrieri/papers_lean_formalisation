import ConjectureE.Ultra.PencilInduction
import ConjectureE.LocalPoints.ProjectiveLocalPoints

/-! # Pseudo-algebraic closedness of ultraproducts of finite fields in characteristic zero -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open ZeroCycle
variable {X : Scheme.{0}} {ι : Type} (U : Ultrafilter ι) (G : ι → Type)
    [∀ i, Field (G i)] [∀ i, Finite (G i)] [CharZero (Product U G)]

/-- Every nonempty open of a geometrically integral scheme locally of finite type
over the ultraproduct contains a rational point. -/
theorem rational_points (p : X ⟶ Spec (.of (Product U G)))
    [GeometricallyIntegral p] [LocallyOfFiniteType p] (V : X.Opens)
    (hv : (V : Set X).Nonempty) :
    ∃ x : Spec (.of (Product U G)) ⟶ X, x ≫ p = 𝟙 _ ∧ ∀ u, x u ∈ V := by
  let F := Product U G
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton p
  obtain ⟨z,hz⟩ := hv
  obtain ⟨B,j,hj,y,_⟩ := Scheme.exists_Spec_apply_eq (X := V.toScheme) ⟨z,hz⟩
  let i := j ≫ V.ι
  haveI : Nonempty (Spec B) := ⟨y⟩
  haveI : IsDomain B := (affine_isIntegral_iff B).mp (isIntegral_of_isOpenImmersion i)
  letI : Algebra F B := (Spec.preimage (i ≫ p)).hom.toAlgebra
  have e : i ≫ p = toBase F B := (Spec.map_preimage (i ≫ p)).symm
  haveI : Algebra.FiniteType F B := by
    apply RingHom.finiteType_algebraMap.mp
    change (Spec.preimage (i ≫ p)).hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := Spec.preimage (i ≫ p))).mp
    rw [Spec.map_preimage]
    infer_instance
  have h : UniversalDomain F B := fun E _ _ => LocalPoints.tensor_domain E p i e
  obtain ⟨g,_⟩ := Pencil.affine_points U G B h 1 one_ne_zero
  let v := Spec.map (CommRingCat.ofHom g.toRingHom)
  refine ⟨v ≫ i,?_,fun u => (j (v u)).property⟩
  rw [Category.assoc,e]
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp,← Spec.map_id]
  congr 1
  ext a
  exact g.commutes a

theorem rational_point (p : X ⟶ Spec (.of (Product U G)))
    [GeometricallyIntegral p] [LocallyOfFiniteType p] :
    ∃ x : Spec (.of (Product U G)) ⟶ X, x ≫ p = 𝟙 _ := by
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton p
  obtain ⟨x,hx,_⟩ := rational_points U G p ⊤ Set.univ_nonempty
  exact ⟨x,hx⟩

end
end ConjectureE.Ultra
