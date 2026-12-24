import ConjectureE.GeometricCohomology.Jets.FrameChart
import ConjectureE.GeometricCohomology.Jets.AffineCore

/-! # Analytic density of basic opens on standard smooth affine charts -/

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

theorem polynomial_identity {P : MvPolynomial (Fin m) ℂ} {a : Fin m → ℂ}
    (h : ∀ᶠ u in 𝓝 a, MvPolynomial.eval u P = 0) : P = 0 := by
  have hh : AnalyticOnNhd ℂ (fun u => MvPolynomial.eval u P) Set.univ :=
    fun z _ => holomorphic_eval P z
  have he := hh.eq_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const) h
  exact MvPolynomial.funext fun z => (congrFun he z).trans (map_zero _).symm

theorem affine_identity [IsDomain A] [Algebra.FiniteType ℂ A]
    (hd : ringKrullDim A = ↑m) {t : Fin m → A} {e : A →ₐ[ℂ] ℂ}
    (C : CoordinateChart t e) {a : A} (h : ∀ᶠ u in 𝓝 e, u a = 0) : a = 0 := by
  by_contra ha
  obtain ⟨P,hP,b,hb⟩ := divisor_relation (k := ℂ) t (by rwa [Nat.card_fin]) ha
  apply hP
  apply polynomial_identity (a := coordinates t e)
  have ht := C.map.continuousAt C.mem
  rw [ContinuousAt,C.centre] at ht
  filter_upwards [ht.eventually h,C.section_eq] with u hu heu
  have H := congrArg (fun z => C.map u z) hb
  change (C.map u).comp (MvPolynomial.aeval (R := ℂ) t) P = _ at H
  rw [MvPolynomial.comp_aeval,MvPolynomial.aeval_eq_eval] at H
  change MvPolynomial.eval (coordinates t (C.map u)) P = C.map u (a * b) at H
  rwa [heu,map_mul,hu,zero_mul] at H

variable [IsDomain A] [hA : Algebra.IsStandardSmoothOfRelativeDimension m ℂ A]

theorem standard_dimension : ringKrullDim A = ↑m := by
  haveI := standard_map (algebraMap ℂ A)
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap m).mpr hA)
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact field_dimension (n := m) (sp (algebraMap ℂ A))

include hA in
theorem dense_principal {a : A} (ha : a ≠ 0) :
    Dense {e : A →ₐ[ℂ] ℂ | e a ≠ 0} := by
  haveI := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth m (R := ℂ) (S := A)
  obtain ⟨F⟩ := Frame.exists_frame ℂ A m
  intro e
  obtain ⟨C⟩ := frame_chart F e
  rw [mem_closure_iff_frequently]
  intro hn
  exact ha (affine_identity (standard_dimension (A := A) (m := m)) C
    (hn.mono fun _ h => not_ne_iff.mp h))

include hA in
theorem affine_preconnected : PreconnectedSpace (A →ₐ[ℂ] ℂ) := by
  haveI := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth m (R := ℂ) (S := A)
  obtain ⟨a,ha,hU⟩ := affine_core A
  have hd := dense_principal (m := m) ha
  refine preconnectedSpace_iff_clopen.mpr fun U h => or_iff_not_imp_left.mpr fun hne => ?_
  obtain ⟨e,he,he'⟩ := hd.exists_mem_open h.isOpen (Set.nonempty_iff_ne_empty.mpr hne)
  exact Set.eq_univ_of_forall fun f =>
    h.isClosed.closure_subset_iff.mpr (fun z hz => hU U h e z he hz he') (hd f)

end Connected

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
