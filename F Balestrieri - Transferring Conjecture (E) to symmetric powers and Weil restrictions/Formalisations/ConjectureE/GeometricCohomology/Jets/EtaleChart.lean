import ConjectureE.GeometricCohomology.Jets.StandardChart

/-! # Étale coordinates on complex points -/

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

variable [Algebra ℂ A] [Algebra ℂ B] {m : ℕ}

theorem restrict_open (f : A →ₐ[ℂ] B) [IsOpenImmersion (sp f.toRingHom)] :
    IsOpenEmbedding (fun e : B →ₐ[ℂ] ℂ => e.comp f) := by
  let p := sp (algebraMap ℂ A)
  have he : 𝟙 _ ≫ p = sp (algebraMap ℂ A) := Category.id_comp _
  have hf : sp f.toRingHom ≫ p = sp (algebraMap ℂ B) :=
    (sp_comp _ _).trans (congrArg sp f.comp_algebraMap)
  refine IsOpenEmbedding.of_comp _ (point_embedding _ he) ?_
  have h : point (𝟙 _) he ∘ (fun e : B →ₐ[ℂ] ℂ => e.comp f) = point (sp f.toRingHom) hf := by
    funext e
    apply Subtype.ext
    change sp (e.toRingHom.comp f.toRingHom) ≫ 𝟙 _ = sp e.toRingHom ≫ sp f.toRingHom
    rw [Category.comp_id,sp_comp]
  rw [h]
  exact point_embedding _ hf

theorem CoordinateChart.restrict (f : A →ₐ[ℂ] B) [IsOpenImmersion (sp f.toRingHom)]
    (t : Fin m → A) (t' : Fin m → B) (ht : f ∘ t = t')
    (e : A →ₐ[ℂ] ℂ) (e' : B →ₐ[ℂ] ℂ) (he : e'.comp f = e)
    (C : CoordinateChart t' e') : Nonempty (CoordinateChart t e) := by
  subst e t'
  haveI : Nonempty (B →ₐ[ℂ] ℂ) := ⟨e'⟩
  let D := IsOpenEmbedding.toOpenPartialHomeomorph _ (restrict_open f)
  refine ⟨C.map.trans D,⟨C.mem,?_⟩,?_,C.section_eq,?_⟩
  · rw [show D.source = Set.univ from IsOpenEmbedding.toOpenPartialHomeomorph_source ..]
    exact Set.mem_univ _
  · exact congrArg D C.centre
  · exact C.analytic.mono fun u hu b => hu (f b)

theorem localize_character (e : A →ₐ[ℂ] ℂ) (a : A) (ha : e a ≠ 0) :
    ∃ e' : Localization.Away a →ₐ[ℂ] ℂ,
      e'.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away a)) = e := by
  let B := Localization.Away a
  have hu : IsUnit (e.toRingHom a) := isUnit_iff_ne_zero.mpr ha
  let g : B →+* ℂ := IsLocalization.Away.lift a hu
  have he (x : A) : g (algebraMap A B x) = e x := IsLocalization.Away.lift_eq _ hu x
  have hb (b : ℂ) : g (algebraMap ℂ B b) = b := by
    rw [IsScalarTower.algebraMap_apply ℂ A B,he,e.commutes]
    rfl
  exact ⟨⟨g,hb⟩,DFunLike.ext _ _ he⟩

theorem etale_coordinates (t : Fin m → A)
    (ht : (MvPolynomial.aeval (R := ℂ) t).toRingHom.Etale) (e : A →ₐ[ℂ] ℂ) :
    Nonempty (CoordinateChart t e) := by
  let f := MvPolynomial.aeval (R := ℂ) t
  letI : Algebra (Polys m) A := f.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (Polys m) A := IsScalarTower.of_algebraMap_eq fun b =>
    (f.commutes b).symm
  haveI : Algebra.Etale (Polys m) A := RingHom.etale_algebraMap.mp ht
  haveI := RingHom.ker_isPrime e.toRingHom
  obtain ⟨a,ha,h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := Polys m)
    (RingHom.ker e.toRingHom)
  let B := Localization.Away a
  haveI : IsScalarTower ℂ (Polys m) B := by
    refine IsScalarTower.of_algebraMap_eq fun b => ?_
    rw [IsScalarTower.algebraMap_apply ℂ A B,IsScalarTower.algebraMap_apply (Polys m) A B,
      ← IsScalarTower.algebraMap_apply ℂ (Polys m) A]
  let g := IsScalarTower.toAlgHom ℂ A B
  haveI : IsOpenImmersion (sp g.toRingHom) := by
    change IsOpenImmersion (sp (algebraMap A (Localization.Away a)))
    infer_instance
  obtain ⟨e',he⟩ := localize_character e a ha
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := Polys m) (S := B)
  refine CoordinateChart.restrict g t (varTuple B m) ?_ e e' he (standard_coordinates P e').some
  funext i
  change algebraMap A B (t i) = algebraMap (Polys m) B _
  rw [IsScalarTower.algebraMap_apply (Polys m) A B]
  exact congrArg (algebraMap A B) (MvPolynomial.aeval_X (R := ℂ) t i).symm

namespace CoordinateChart

variable {t : Fin m → A} {e : A →ₐ[ℂ] ℂ} (C : CoordinateChart t e)

theorem target : e ∈ C.map.target := by
  have h := C.map.map_source C.mem
  rw [C.centre] at h
  exact h

theorem inverse : C.map.symm e = coordinates t e := by
  exact (congrArg C.map.symm C.centre.symm).trans (C.map.left_inv C.mem)

theorem inverse_eq : ∀ᶠ z in 𝓝 e, C.map.symm z = coordinates t z := by
  have ht : Tendsto C.map.symm (𝓝 e) (𝓝 (coordinates t e)) := by
    rw [← C.inverse]
    exact (C.map.symm.continuousAt C.target).tendsto
  filter_upwards [ht.eventually C.section_eq,C.map.open_target.eventually_mem C.target]
    with z hz hm
  rw [C.map.right_inv hm] at hz
  exact hz.symm

theorem value (u : A) : AnalyticAt ℂ (fun z => C.map z u) (coordinates t e) :=
  C.analytic.self_of_nhds u

end CoordinateChart

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
