import ConjectureE.GeometricCohomology.Jets.AffineConnected
import ConjectureE.GeometricCohomology.Jets.GoodOpen
import Mathlib.Topology.Homotopy.LocallyContractible

/-! # Path connectedness of smooth integral complex varieties -/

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

namespace Connected
open MvPolynomial SmoothDimension
variable [Algebra ℂ A] {m : ℕ}

theorem character_contractible (m : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension m ℂ A] :
    StronglyLocallyContractibleSpace (A →ₐ[ℂ] ℂ) := by
  constructor
  intro e
  haveI := e.toRingHom.domain_nontrivial
  obtain ⟨F⟩ := Frame.exists_frame ℂ A m
  obtain ⟨C⟩ := frame_chart F e
  apply chart_contractible C.map
  have H := C.map.map_source C.mem
  rwa [C.centre] at H

theorem standard_path (m : ℕ) [IsDomain A] [Algebra.IsStandardSmoothOfRelativeDimension m ℂ A]
    (e f : A →ₐ[ℂ] ℂ) : Joined e f := by
  haveI := character_contractible (A := A) m
  haveI := affine_preconnected (A := A) (m := m)
  haveI : ConnectedSpace (A →ₐ[ℂ] ℂ) := ⟨⟨e⟩⟩
  haveI := PathConnectedSpace.of_locPathConnectedSpace (X := A →ₐ[ℂ] ℂ)
  exact PathConnectedSpace.joined _ _

variable (p : X ⟶ Spec CField)

theorem local_path [AlgebraicGeometry.IsIntegral X] [Smooth p] (x : Pt p) :
    ∃ U : X.Opens, support x ∈ U ∧ ∀ y : Pt p, support y ∈ U → Joined x y := by
  obtain ⟨m,hm⟩ := global_dimension p
  obtain ⟨A,i,f,hi,hx,hf,hf'⟩ := standard_chart (n := m) p (support x)
  letI : Algebra ℂ A := f.toAlgebra
  haveI := hf'.toAlgebra
  haveI : Nonempty (Spec A) := ⟨hx.choose⟩
  haveI := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion i)
  have he : i ≫ p = sp (algebraMap ℂ A) := hf
  obtain ⟨e,he'⟩ := point_morphism i he x hx
  refine ⟨i.opensRange,hx,fun y hy => ?_⟩
  obtain ⟨d,hd⟩ := point_morphism i he y hy
  rw [← he',← hd]
  exact (standard_path m e d).map (fun c => c.map (point_continuous i he))

/-- Complex points of any smooth integral scheme locally of finite type
over the complex numbers are path connected in the analytic topology.
In particular no properness hypothesis is needed. -/
theorem path_connected [AlgebraicGeometry.IsIntegral X] [Smooth p] :
    PathConnectedSpace (Pt p) := by
  obtain ⟨z,hz,_⟩ := point_in p isOpen_univ.isLocallyClosed Set.univ_nonempty
  refine ⟨⟨⟨z,hz⟩⟩,fun x y => ?_⟩
  obtain ⟨U,hx,hu⟩ := local_path p x
  obtain ⟨V,hy,hv⟩ := local_path p y
  have hn := (U.isOpen.dense ⟨support x,hx⟩).inter_open_nonempty _ V.isOpen ⟨support y,hy⟩
  obtain ⟨w,hw,hv',hu'⟩ := point_in p (V.isOpen.inter U.isOpen).isLocallyClosed hn
  exact (hu ⟨w,hw⟩ hu').trans (hv ⟨w,hw⟩ hv').symm

theorem smooth_contractible (m : ℕ) [SmoothOfRelativeDimension m p] :
    StronglyLocallyContractibleSpace (Pt p) := by
  constructor
  intro x
  obtain ⟨A,i,f,hi,hx,hf,hf'⟩ := standard_chart (n := m) p (support x)
  letI : Algebra ℂ A := f.toAlgebra
  haveI := hf'.toAlgebra
  have he : i ≫ p = sp (algebraMap ℂ A) := hf
  obtain ⟨e,he'⟩ := point_morphism i he x hx
  haveI := e.toRingHom.domain_nontrivial
  haveI : Nonempty (A →ₐ[ℂ] ℂ) := ⟨e⟩
  obtain ⟨F⟩ := Frame.exists_frame ℂ A m
  obtain ⟨C⟩ := frame_chart F e
  let V := IsOpenEmbedding.toOpenPartialHomeomorph _ (point_embedding i he)
  apply chart_contractible (C.map.trans V)
  have hc : coordinates F.t e ∈ (C.map.trans V).source := by
    refine ⟨C.mem,?_⟩
    change C.map (coordinates F.t e) ∈ V.source
    rw [show V.source = Set.univ from IsOpenEmbedding.toOpenPartialHomeomorph_source ..]
    exact Set.mem_univ _
  have H := (C.map.trans V).map_source hc
  have H' : (C.map.trans V) (coordinates F.t e) = x := (congrArg V C.centre).trans he'
  rwa [H'] at H

end Connected

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
