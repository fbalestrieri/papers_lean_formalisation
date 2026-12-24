import ConjectureE.GeometricCohomology.Restriction.LineSections
import ConjectureE.GeometricCohomology.Restriction.FiniteCokernel

/-! # Finite spaces of holomorphic sections -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Cartan
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter Metric Complex
variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s t u : Set M} {x : M} {n m : ℕ}

variable {A : Arcs M} {B : Arcs N} {ι κ J : Type}

namespace Line

variable {L : Line A ι} {v : J → ι} {P Q : Blocks L v}

theorem finite_of_ball (h : TotallyBounded (closedBall (0 : F) 1)) : Module.Finite ℂ F := by
  obtain ⟨s,hs,hf,hi⟩ := Metric.finite_approx_of_totallyBounded h (1/2) (by norm_num)
  let V := Submodule.span ℂ s
  haveI : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ hf
  haveI := FiniteDimensional.complete ℂ V
  apply Module.Finite.of_surjective V.subtypeL.toLinearMap
  apply onto_of_approx V.subtypeL (b := 1) zero_le_one
  intro y hy
  obtain ⟨x,hx,he⟩ := Set.mem_iUnion₂.mp (hi (show y ∈ closedBall 0 1 by simp [hy]))
  refine ⟨⟨x,Submodule.subset_span hx⟩,?_,?_⟩
  · change ‖x‖ ≤ _
    simpa using hs hx
  · rw [mem_ball,dist_eq_norm] at he
    exact he.le

theorem finite_of_image {G : Type} [AddCommGroup G] [Module ℂ G] (f : G →ₗ[ℂ] F)
    (hi : Function.Injective f) (h : IsCompact (closure (f '' {x | ‖f x‖ ≤ 1}))) :
    Module.Finite ℂ G := by
  let V := LinearMap.range f
  have hc : TotallyBounded (closedBall (0 : V) 1) := by
    refine (totallyBounded_preimage
      (isUniformEmbedding_subtype_val (p := fun y => y ∈ V)).isUniformInducing
      h.totallyBounded).subset ?_
    rintro ⟨y,x,rfl⟩ hx
    apply subset_closure
    rw [mem_closedBall,dist_zero_right] at hx
    exact ⟨x,hx,rfl⟩
  haveI := finite_of_ball hc
  exact Module.Finite.of_injective f.rangeRestrict fun _ _ he => hi (congrArg Subtype.val he)

variable (Q) in
def compactSec : L.sections →ₗ[ℂ] Q.Cozero where
  toFun s := fun i =>
    space.lift _ (((s.2.1 _).mono (Q.inside i)).continuousOn)
      ((s.2.1 _).mono (Q.inside_open i))
  map_add' s t := funext fun i => space.ext fun x hx => by
    rw [Pi.add_apply,space.add _ _ hx]
    simp only [space.lift_apply hx]
    rfl
  map_smul' a s := funext fun i => space.ext fun x hx => by
    rw [RingHom.id_apply,Pi.smul_apply,space.smul _ _ hx]
    simp only [space.lift_apply hx]
    rfl

theorem compact_sec_ev (s : L.sections) (i : J) (hi : x ∈ Q.K i) :
    space.ev (compactSec Q s i) x = s.val (v i) x :=
  space.val (compactSec Q s i) hi

theorem compact_sec_injective (Q : Blocks L v) : Function.Injective (compactSec Q) := by
  intro s t h
  refine section_ext fun i x hx => ?_
  obtain ⟨j,hj⟩ := Q.covered x
  rw [s.2.2.2 _ _ _ hx (Q.inside_open j hj),t.2.2.2 _ _ _ hx (Q.inside_open j hj),
    ← compact_sec_ev _ j (interior_subset hj),← compact_sec_ev _ j (interior_subset hj),h]

theorem finite_sections [CompactSpace M] [T2Space M] (a : Modelled A n) (L : Line A ι) :
    Module.Finite ℂ L.sections := by
  obtain ⟨J,f,v,P,Q,_,h⟩ := L.blocks a
  refine finite_of_image (G := L.sections) (F := Q.Cozero) (compactSec Q)
    (compact_sec_injective Q) ?_
  let S := compactSec Q '' {x | ‖compactSec Q x‖ ≤ 1}
  let T i := (fun z : Q.Cozero => z i) '' S
  have hc (i : J) : IsCompact (closure (T i)) := by
    refine space.compact a (h i) _ (r := ‖P.transitions‖) ?_
    rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
    refine ⟨_,(s.2.1 _).mono (P.inside_open i),?_,fun _ hx => compact_sec_ev s i hx⟩
    intro x hx
    obtain ⟨j,hj⟩ := Q.covered x
    have hj' := h j (interior_subset hj)
    rw [s.2.2.2 _ _ _ (P.inside_open _ hx) (P.inside_open _ hj'),norm_mul,
      ← compact_sec_ev _ j (interior_subset hj)]
    have hb : ‖space.ev (compactSec Q s j) x‖ ≤ 1 :=
      (space.norm_ev _ (interior_subset hj)).trans ((norm_le_pi_norm _ _).trans hs)
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans
      (Blocks.transition_bound (interior_subset hx) (interior_subset hj'))
  change IsCompact (closure S)
  refine IsCompact.of_isClosed_subset (s := {c : Q.Cozero | ∀ i, c i ∈ closure (T i)})
    (isCompact_pi_infinite hc) isClosed_closure ?_
  intro z hz i
  exact image_closure_subset_closure_image (continuous_apply i) ⟨z,hz,rfl⟩

end Line

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
