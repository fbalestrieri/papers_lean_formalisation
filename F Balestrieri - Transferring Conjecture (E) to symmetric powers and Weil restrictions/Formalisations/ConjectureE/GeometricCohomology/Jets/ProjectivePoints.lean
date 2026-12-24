import ConjectureE.GeometricCohomology.Jets.FrameChart
import ConjectureE.GeometricCohomology.PuncturedGenerator
import ConjectureE.GeometricCohomology.ParameterCharts
import Mathlib.Topology.Metrizable.Urysohn

/-! # Affine and projective analytic parameter coordinates -/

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

open ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra

variable {m n d r : ℕ}

def evaluation (m : ℕ) : (Fin m → ℂ) ≃ₜ (Polys m →ₐ[ℂ] ℂ) where
  toFun := MvPolynomial.aeval (R := ℂ)
  invFun := coordinates MvPolynomial.X
  left_inv := fun v => funext (MvPolynomial.aeval_X v)
  right_inv := fun e => by
    ext i
    exact MvPolynomial.aeval_X _ _
  continuous_toFun := continuous_character.mpr fun b =>
    continuous_iff_continuousAt.mpr fun x => (holomorphic_eval b x).continuousAt
  continuous_invFun := coordinates_continuous _

abbrev Projective (r : ℕ) := Pt (projectiveStructure ℂ r)

variable (l : Fin (r+1))

def parameter (v : Fin r → ℂ) : Projective r :=
  point (parameterChart ℂ l) (parameterChart_over ℂ l) (evaluation r v)

theorem parameter_eq (v : Fin r → ℂ) :
    morphism (parameter l v) = sp (MvPolynomial.eval v) ≫ parameterChart ℂ l := rfl

theorem parameter_coordinates (v : Fin r → ℂ) :
    morphism (parameter l v) =
      affinePoint (RingHom.id ℂ) (GeometricCohomology.coordinates l v) l (coordinates_self ..) :=
  parameterChart_point _ _ _ _

theorem parameter_embedding : IsOpenEmbedding (parameter l) :=
  (point_embedding _ (parameterChart_over ℂ l)).comp (evaluation r).isOpenEmbedding

def parameterHomeo : OpenPartialHomeomorph (Fin r → ℂ) (Projective r) :=
  IsOpenEmbedding.toOpenPartialHomeomorph _ (parameter_embedding l)

theorem parameter_source : (parameterHomeo l).source = Set.univ :=
  IsOpenEmbedding.toOpenPartialHomeomorph_source ..

theorem parameter_image :
    Set.range (parameter l) = support (p := projectiveStructure ℂ r) ⁻¹' Set.range (parameterChart ℂ l) := by
  rw [← point_image _ (parameterChart_over ℂ l)]
  change Set.range (point _ (parameterChart_over ℂ l) ∘ (evaluation r)) = _
  rw [Set.range_comp,(evaluation r).surjective.range_eq,Set.image_univ]

theorem parameter_cover (x : Projective r) : ∃ l, x ∈ Set.range (parameter l) := by
  obtain ⟨l,h⟩ := GeometricCohomology.parameter_cover ℂ (support x)
  exact ⟨l,by rw [parameter_image]; exact h⟩

theorem parameter_bounded (x : Projective r) :
    ∃ (t : Fin (r+1)) (v : Fin r → ℂ), ‖v‖ ≤ 1 ∧ parameter t v = x := by
  obtain ⟨l,u,rfl⟩ := parameter_cover x
  let a := GeometricCohomology.coordinates l u
  obtain ⟨t,_,ht⟩ := Finset.univ.exists_max_image (fun i => ‖a i‖) Finset.univ_nonempty
  have hn : a t ≠ 0 := by
    intro h
    have H := ht l (Finset.mem_univ _)
    rw [h,show a l = 1 from coordinates_self ..,NormOneClass.norm_one,norm_zero] at H
    exact one_pos.not_ge H
  let v (i : Fin r) := a (t.succAbove i) / a t
  have he (i : Fin (r+1)) : a i = a t * GeometricCohomology.coordinates t v i := by
    refine Fin.succAboveCases t ?_ (fun j => ?_) i
    · simp
    · rw [coordinates_other]
      exact (mul_div_cancel₀ _ hn).symm
  refine ⟨t,v,(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_,Subtype.ext ?_⟩
  · rw [show v i = _ from rfl,norm_div]
    exact div_le_one_of_le₀ (ht _ (Finset.mem_univ _)) (norm_nonneg _)
  · change morphism (parameter t v) = morphism (parameter l u)
    rw [parameter_coordinates,parameter_coordinates]
    exact affinePoint_scaled _ _ _ (a t) he _ _ _ _

theorem projective_compact (r : ℕ) : CompactSpace (Projective r) := by
  have he : Set.univ = ⋃ t : Fin (r+1), parameter t '' Metric.closedBall 0 1 := by
    refine Set.eq_univ_of_forall (fun x => ?_) |>.symm
    obtain ⟨t,v,hv,h⟩ := parameter_bounded x
    exact Set.mem_iUnion.mpr ⟨t,v,by rwa [Metric.mem_closedBall,dist_zero_right],h⟩
  constructor
  rw [he]
  exact isCompact_iUnion fun t =>
    (isCompact_closedBall _ _).image (parameter_embedding t).continuous

theorem coordinates_continuous_projective (i : Fin (r+1)) :
    Continuous (fun v : Fin r → ℂ => GeometricCohomology.coordinates l v i) := by
  refine Fin.succAboveCases l ?_ (fun t => ?_) i
  · simp only [coordinates_self]
    exact continuous_const
  · simp only [coordinates_other]
    exact continuous_apply _

theorem parameter_eq_iff (t : Fin (r+1)) (u v : Fin r → ℂ) :
    parameter l u = parameter t v ↔ ∀ i,
      GeometricCohomology.coordinates t v i = GeometricCohomology.coordinates t v l * GeometricCohomology.coordinates l u i := by
  have he : parameter l u = parameter t v ↔
      morphism (parameter l u) = morphism (parameter t v) := Subtype.ext_iff
  rw [he,parameter_coordinates,parameter_coordinates]
  exact ⟨fun h => affinePoint_scale h,fun h => affinePoint_scaled _ _ _ _ h _ _ _ _⟩

theorem projective_hausdorff (r : ℕ) : T2Space (Projective r) := by
  apply t2_iff_isClosed_diagonal.mpr
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  rintro ⟨x,y⟩ hxy
  obtain ⟨l,u,rfl⟩ := parameter_cover x
  obtain ⟨t,v,rfl⟩ := parameter_cover y
  let f := Prod.map (parameter l) (parameter t)
  have ho : IsOpenMap f :=
    (parameter_embedding l).isOpenMap.prodMap (parameter_embedding t).isOpenMap
  apply ho.nhds_le (u,v)
  change f ⁻¹' (Set.diagonal (Projective r))ᶜ ∈ 𝓝 (u,v)
  refine IsOpen.mem_nhds ?_ hxy
  rw [Set.preimage_compl]
  rw [isOpen_compl_iff]
  have he : f ⁻¹' Set.diagonal (Projective r) =
      ⋂ i, {w | GeometricCohomology.coordinates t w.2 i = GeometricCohomology.coordinates t w.2 l * GeometricCohomology.coordinates l w.1 i} := by
    ext w
    rw [Set.mem_iInter]
    exact parameter_eq_iff ..
  rw [he]
  refine isClosed_iInter fun i => isClosed_eq
    ((coordinates_continuous_projective t i).comp continuous_snd) ?_
  exact ((coordinates_continuous_projective t l).comp continuous_snd).mul
    ((coordinates_continuous_projective l i).comp continuous_fst)

open TopologicalSpace

theorem projective_secondCountable (r : ℕ) : SecondCountableTopology (Projective r) := by
  let U (l : Fin (r+1)) := Set.range (parameter l)
  haveI (l : Fin (r+1)) : SecondCountableTopology (U l) :=
    (parameter_embedding l).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := U)
    (fun l => (parameter_embedding l).isOpen_range)
  exact Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr (parameter_cover x))

theorem projective_metrizable (r : ℕ) : MetrizableSpace (Projective r) := by
  haveI := projective_compact r
  haveI := projective_hausdorff r
  haveI := projective_secondCountable r
  infer_instance

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
