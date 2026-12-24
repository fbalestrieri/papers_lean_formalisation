import Transfer.ExtensionsGlobal
import Transfer.ExtensionsPrimitive

/-! # Local stability of a product of fields

Choose a primitive element with separable polynomial. Each component of
the element has a local branch of roots. Openness of linear independence
keeps the powers of the resulting tuple a basis of the product.
-/

open Filter Topology Polynomial
namespace ConjectureE.Transfer
open LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {d : ℕ}

private theorem present_of_basis {K A : Type} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [Nontrivial A] (a : Fin d → K) (z : A)
    (hd : Module.finrank K A = d) (hz : aeval z (monicForm a) = 0)
    (hi : LinearIndependent K fun i : Fin d => z ^ i.val) :
    Nonempty (AdjoinRoot (monicForm a) ≃ₐ[K] A) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (hd ▸ Module.finrank_pos)
  haveI := (form_monic a).finite_adjoinRoot
  let f := AdjoinRoot.liftAlgHom (monicForm a) (Algebra.ofId K A) z hz
  have hs : Function.Surjective f := by
    apply (LinearMap.range_eq_top (f := f.toLinearMap)).mp
    apply top_unique
    rw [← hi.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin,hd])]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    refine ⟨AdjoinRoot.root _ ^ i.val,?_⟩
    rw [AlgHom.toLinearMap_apply,map_pow,AdjoinRoot.liftAlgHom_root]
  have he : Module.finrank K (AdjoinRoot (monicForm a)) = Module.finrank K A := by
    rw [(AdjoinRoot.powerBasis' (form_monic a)).finrank,AdjoinRoot.powerBasis'_dim,form_degree,hd]
  exact ⟨AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he (f := f.toLinearMap)).mpr hs,hs⟩⟩

variable {K : Type} [NontriviallyNormedField K]

private theorem branch {L : Type} [NontriviallyNormedField L] [NormedAlgebra K L] [CompleteSpace L]
    (a : Fin d → K) (z : L) (hz : aeval z (monicForm a) = 0)
    (hs : (monicForm a).Separable) :
    ∃ b : (Fin d → K) → L, Tendsto b (𝓝 a) (𝓝 z) ∧
      ∀ᶠ c in 𝓝 a, aeval (b c) (monicForm c) = 0 := by
  let p (c : Fin d → K) := (monicForm c).map (algebraMap K L)
  let t (c : Fin d → K) (j : Fin (d+1)) := (p c).coeff j.val
  have hc : Continuous t := by
    apply continuous_pi
    intro j
    simp only [t,p,coeff_map]
    exact (continuous_algebraMap K L).comp (form_continuous id (fun i => continuous_apply i) _)
  have hdeg (c) : (p c).natDegree < d+1 := by
    rw [show p c = _ from rfl,natDegree_map,form_degree]; omega
  have hn := hs.aeval_derivative_ne_zero hz
  rw [aeval_def,← eval_map] at hn hz
  rw [← derivative_map] at hn
  obtain ⟨b,hb,hb'⟩ := root_branch (p a) (hdeg a) z hz hn
  refine ⟨b ∘ t,hb.comp (hc.tendsto a),?_⟩
  apply ((hc.tendsto a).eventually hb').mono
  intro c he
  rw [aeval_def,← eval_map]
  exact (evaluate_coeff (p c) (hdeg c) _).symm.trans he

theorem openPresentation_product [CompleteSpace K] [CharZero K]
    {ι : Type} [Fintype ι] [Nonempty ι] (E : ι → Type)
    [∀ i, NontriviallyNormedField (E i)] [∀ i, NormedAlgebra K (E i)]
    [∀ i, Module.Finite K (E i)] [∀ i, CompleteSpace (E i)]
    (hd : Module.finrank K (∀ i, E i) = d) : OpenPresentation d K (∀ i, E i) := by
  obtain ⟨x,hx,hs⟩ := primitive_product K E
  let a : Fin d → K := fun j => (minpoly K x).coeff j.val
  have he : monicForm a = minpoly K x := by
    apply monic_ext (form_monic _) (minpoly.monic (IsIntegral.of_finite K x))
      (form_degree _) (hx.trans hd)
    exact fun j hj => form_low a j hj
  rw [← he] at hs
  have hz (i : ι) : aeval (x i) (monicForm a) = 0 := by
    change aeval ((Pi.evalAlgHom K E i) x) _ = _
    rw [he,aeval_algHom_apply,minpoly.aeval,map_zero]
  choose b hb hb' using fun i => branch a (x i) (hz i) hs
  let y (c : Fin d → K) (i : ι) := b i c
  have ht : Tendsto y (𝓝 a) (𝓝 x) := tendsto_pi_nhds.mpr hb
  have hl : LinearIndependent K (fun j : Fin d => x ^ j.val) := by
    have h := linearIndependent_pow (K := K) x
    rw [hx,hd] at h
    exact h
  have hh : Tendsto (fun c => fun j : Fin d => y c ^ j.val) (𝓝 a)
      (𝓝 (fun j : Fin d => x ^ j.val)) := tendsto_pi_nhds.mpr fun j => ht.pow _
  have ev : ∀ᶠ c in 𝓝 a, Nonempty (AdjoinRoot (monicForm c) ≃ₐ[K] (∀ i, E i)) := by
    filter_upwards [hh.eventually hl.eventually,eventually_all.mpr hb'] with c hi hr
    apply present_of_basis c (y c) hd _ hi
    funext i
    change (Pi.evalAlgHom K E i) (aeval (y c) _) = _
    rw [← aeval_algHom_apply]
    exact hr i
  obtain ⟨U,hu,ho,ha⟩ := mem_nhds_iff.mp ev
  exact ⟨U,ho,⟨a,ha⟩,fun _ h => hu h⟩

end
end ConjectureE.Transfer
