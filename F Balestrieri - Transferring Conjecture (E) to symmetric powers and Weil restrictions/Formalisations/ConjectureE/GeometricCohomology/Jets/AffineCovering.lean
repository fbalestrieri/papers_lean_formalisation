import ConjectureE.GeometricCohomology.Jets.PathConnected

/-! # Properness on complex points of a finite affine morphism -/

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

namespace Covering
open CategoryTheory.Limits
variable [Algebra ℂ A] [Algebra ℂ B] {m : ℕ}

abbrev asFunction (e : A →ₐ[ℂ] ℂ) : A → ℂ := e

theorem functions_closed :
    IsClosedEmbedding (asFunction (A := A)) := by
  refine ⟨IsEmbedding.induced (fun _ _ h => AlgHom.ext (congrFun h)),?_⟩
  have he : Set.range (asFunction (A := A)) =
      (⋂ a, ⋂ b, {f | f (a+b) = f a + f b}) ∩
      (⋂ a, ⋂ b, {f | f (a*b) = f a * f b}) ∩
      (⋂ c : ℂ, {f | f (algebraMap ℂ A c) = c}) := by
    ext f
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq]
    constructor
    · rintro ⟨e,rfl⟩
      exact ⟨⟨map_add e,map_mul e⟩,fun a => e.commutes a⟩
    · rintro ⟨⟨ha,hm⟩,hc⟩
      have hz := hc 0
      have ho := hc 1
      rw [map_zero] at hz
      rw [map_one] at ho
      let g : A →+* ℂ := {
        toFun := f
        map_zero' := hz
        map_one' := ho
        map_add' := ha
        map_mul' := hm }
      exact ⟨⟨g,hc⟩,rfl⟩
  rw [he]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq
      (continuous_apply _) (by fun_prop)
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq
      (continuous_apply _) (by fun_prop)
  · exact isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const

theorem character_metrizable [Algebra.FiniteType ℂ A] :
    TopologicalSpace.MetrizableSpace (A →ₐ[ℂ] ℂ) := by
  obtain ⟨n,g,hg⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial (R := ℂ) (S := A)).mp
    inferInstance
  rw [MvPolynomial.aeval_unique g] at hg
  let t := g ∘ MvPolynomial.X
  choose P hP using hg
  let u := fun x : n → ℂ => fun a => MvPolynomial.eval x (P a)
  have hc : Continuous u := by
    refine continuous_pi fun a => ?_
    change Continuous (fun x => MvPolynomial.eval x (P a))
    induction P a using MvPolynomial.induction_on with
    | C _ => simp only [MvPolynomial.eval_C]; exact continuous_const
    | add _ _ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
    | mul_X _ i h => simp only [map_mul,MvPolynomial.eval_X]; exact h.mul (continuous_apply i)
  let v := fun e : A →ₐ[ℂ] ℂ => e ∘ t
  have hv : Continuous v := continuous_pi fun i => eval_continuous (t i)
  have he : u ∘ v = asFunction := by
    funext e a
    have H := congrArg e (hP a)
    change e.comp (MvPolynomial.aeval (R := ℂ) t) (P a) = _ at H
    rw [MvPolynomial.comp_aeval,MvPolynomial.aeval_eq_eval] at H
    exact H
  exact (IsEmbedding.of_comp hv hc
    (by rw [he]; exact functions_closed.isEmbedding)).metrizableSpace

variable (f : A →ₐ[ℂ] B)

abbrev restriction (x : B →ₐ[ℂ] ℂ) : A →ₐ[ℂ] ℂ := x.comp f

theorem restriction_continuous : Continuous (restriction f) :=
  continuous_character.mpr fun a => eval_continuous (f a)

open Polynomial
open scoped NNReal

theorem finite_bound (hf : f.toRingHom.Finite) {K : Set (A →ₐ[ℂ] ℂ)} (hK : IsCompact K)
    (b : B) : ∃ M : ℝ, ∀ e : B →ₐ[ℂ] ℂ, restriction f e ∈ K → ‖e b‖ ≤ M := by
  obtain ⟨P,hP,hb⟩ := hf.to_isIntegral b
  let bound := fun x : A →ₐ[ℂ] ℂ => (∑ i ∈ Finset.range P.natDegree, ‖x (P.coeff i)‖) + 1
  have hc : Continuous bound :=
    (continuous_finsetSum _ (fun i _ => (eval_continuous (P.coeff i)).norm)).add continuous_const
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M,fun e he => le_trans ?_ ((le_abs_self _).trans (hM _ he))⟩
  let a := (restriction f e).toRingHom
  let Q := P.map a
  have hQ : Q.Monic := hP.map _
  have hr : Q.IsRoot (e b) := by
    rw [IsRoot.def,Polynomial.eval_map]
    change eval₂ (e.toRingHom.comp f.toRingHom) (e.toRingHom b) P = 0
    rw [← hom_eval₂,hb,map_zero]
  have H := (hr.norm_lt_cauchyBound hQ.ne_zero).le
  rw [cauchyBound,hQ.leadingCoeff,nnnorm_one,div_one] at H
  have hu : (Finset.range Q.natDegree).sup (fun i => ‖Q.coeff i‖₊) ≤
      ∑ i ∈ Finset.range Q.natDegree, ‖Q.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖Q.coeff i‖₊)
      (fun _ _ => zero_le) hi
  have H' := NNReal.coe_le_coe.mpr (H.trans (add_le_add_left hu 1))
  simpa only [Q,hP.natDegree_map,coeff_map,NNReal.coe_sum,NNReal.coe_add,NNReal.coe_one,
    coe_nnnorm] using H'

theorem finite_proper [Algebra.FiniteType ℂ A] (hf : f.toRingHom.Finite) :
    IsProperMap (restriction f) := by
  haveI := character_metrizable (A := A)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨restriction_continuous f,fun K hK => ?_⟩
  choose M hM using finite_bound f hf hK
  have H := functions_closed.isCompact_preimage (isCompact_pi_infinite
    (fun b => isCompact_closedBall (0 : ℂ) (M b)))
  refine H.of_isClosed_subset (hK.isClosed.preimage (restriction_continuous _)) ?_
  intro e he b
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hM b e he

theorem coordinates_local (t : Fin m → A)
    (ht : (MvPolynomial.aeval (R := ℂ) t).toRingHom.Etale) :
    IsLocalHomeomorph (coordinates t) := by
  refine IsLocalHomeomorph.mk _ fun x => ?_
  obtain ⟨C⟩ := etale_coordinates t ht x
  obtain ⟨U,hU,oU,iU⟩ := mem_nhds_iff.mp C.section_eq
  let V := C.map.restrOpen U oU
  have hm : coordinates t x ∈ V.source := ⟨C.mem,iU⟩
  have hx : V (coordinates t x) ∈ V.target := V.map_source hm
  have hc : V (coordinates t x) = x := C.centre
  rw [hc] at hx
  refine ⟨V.symm,hx,fun y hy => ?_⟩
  have he : coordinates t (V (V.symm y)) = V.symm y := hU (V.map_target hy).2
  rwa [V.right_inv hy] at he

theorem etale_local (he : f.toRingHom.Etale)
    (ha : (algebraMap ℂ A).IsStandardSmoothOfRelativeDimension m) :
    IsLocalHomeomorph (restriction f) := by
  obtain ⟨g,hg,hg'⟩ := ha.exists_etale_mvPolynomial
  let a : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A := ⟨g,fun x => DFunLike.congr_fun hg x⟩
  have h₁ := coordinates_local (a ∘ MvPolynomial.X) (by
    rw [← MvPolynomial.aeval_unique a]
    exact hg')
  have h₂ := coordinates_local ((f.comp a) ∘ MvPolynomial.X) (by
    rw [← MvPolynomial.aeval_unique (f.comp a)]
    exact RingHom.Etale.stableUnderComposition _ _ hg' he)
  exact IsLocalHomeomorph.of_comp (g := coordinates (a ∘ MvPolynomial.X)) h₂ h₁ (restriction_continuous f)

theorem finite_etale_cover (hf : f.toRingHom.Finite) (he : f.toRingHom.Etale)
    (ha : (algebraMap ℂ A).IsStandardSmoothOfRelativeDimension m) :
    IsCoveringMap (restriction f) := by
  haveI := (RingHom.isStandardSmoothOfRelativeDimension_algebraMap m).mp ha
  haveI := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth m (R := ℂ) (S := A)
  haveI := functions_closed (A := B) |>.isEmbedding.t2Space
  have hp := finite_proper f hf
  have hl := etale_local f he ha
  intro x
  have h (e) (_ : e ∈ restriction f ⁻¹' {x}) :
      ∃ φ : OpenPartialHomeomorph _ _, e ∈ φ.source ∧ ⇑φ = restriction f :=
    let ⟨φ,hφ,hφ'⟩ := hl e; ⟨φ,hφ,hφ'.symm⟩
  exact hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
    ((hp.isCompact_preimage isCompact_singleton).finite
      (IsDiscrete.of_openPartialHomeomorph _ Set.Subset.rfl h)) h

end Covering

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
