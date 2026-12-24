import ConjectureE.GeometricCohomology.Restriction.AnalyticPullback
import ConjectureE.GeometricCohomology.Restriction.FiniteFirst

/-! # Descent under change of analytic cover -/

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

def makeSection (L : Line A ι) (f : ι → M → ℂ) (h : ∀ i, Hol A (f i) (L.U i))
    (he : ∀ i j x, x ∈ L.U i → x ∈ L.U j → f i x = L.g i j x * f j x) :
    L.sections := by
  refine ⟨fun i => (L.U i).indicator (f i),
    fun i => (h i).congr (L.opened i) (fun _ hx => (Set.indicator_of_mem hx _).symm),
    fun i x hx => Set.indicator_of_notMem hx _,?_⟩
  intro i j x hi hj
  simp only [Set.indicator_of_mem hi,Set.indicator_of_mem hj]
  exact he _ _ _ hi hj

theorem makeSection_apply {f : ι → M → ℂ} {h he} {i : ι} (hx : x ∈ L.U i) :
    (L.makeSection f h he).val i x = f i x :=
  Set.indicator_of_mem hx _

variable (L) (R : Refinement L.U J)

def refineSection : L.sections →ₗ[ℂ] (L.refineTo R).sections where
  toFun s := (L.refineTo R).makeSection (fun i => s.val (R.u i))
    (fun i => (s.2.1 _).mono (R.inside i))
    (fun i j x hi hj => s.2.2.2 _ _ x (R.inside i hi) (R.inside j hj))
  map_add' s t := by
    refine section_ext fun i x hx => ?_
    simp only [makeSection_apply hx,Submodule.coe_add,Pi.add_apply]
  map_smul' a s := by
    refine section_ext fun i x hx => ?_
    simp only [makeSection_apply hx,RingHom.id_apply,Submodule.coe_smul_of_tower,Pi.smul_apply]

theorem refineSection_apply (s : L.sections) (j : J) (hx : x ∈ R.V j) :
    (L.refineSection R s).val j x = s.val (R.u j) x :=
  Set.indicator_of_mem hx _

theorem refine_onto : Function.Surjective (L.refineSection R) := by
  intro t
  choose i hi using R.covered
  let f (a : ι) (x : M) := L.g a (R.u (i x)) x * t.val (i x) x
  have E a j x (hx : x ∈ L.U a) (hj : x ∈ R.V j) :
      f a x = L.g a (R.u j) x * t.val j x := by
    have hc : t.val (i x) x = L.g (R.u (i x)) (R.u j) x * t.val j x :=
      t.2.2.2 (i x) j x (hi x) hj
    dsimp [f]
    rw [hc,← mul_assoc,L.cocycle a _ _ x hx (R.inside _ (hi x)) (R.inside _ hj)]
  have hh a : Hol A (f a) (L.U a) := by
    intro x hx
    refine ((L.hol _ _ x ⟨hx,R.inside _ (hi x)⟩).mul (t.2.1 (i x) x (hi x))).congr ?_
    filter_upwards [(L.opened _).mem_nhds hx,(R.opened _).mem_nhds (hi x)] with y hy hy'
    exact (E a (i x) y hy hy').symm
  have he a b x (ha : x ∈ L.U a) (hb : x ∈ L.U b) : f a x = L.g a b x * f b x := by
    dsimp [f]
    rw [← mul_assoc,L.cocycle a b _ x ha hb (R.inside _ (hi x))]
  refine ⟨L.makeSection f hh he,section_ext fun j x hj => ?_⟩
  have hk := R.inside j hj
  rw [refineSection_apply _ R _ j hj,makeSection_apply hk,E _ j _ hk hj,L.self _ _ hk,one_mul]

/-- The first two terms in the Euler characteristic. -/
def lowEuler : ℤ :=
  (Module.finrank ℂ L.sections : ℤ) - Module.finrank ℂ L.H1

theorem refine_euler [CompactSpace M] [T2Space M] (a : Modelled A n) :
    (L.refineTo R).lowEuler ≤ L.lowEuler := by
  haveI := L.finite_sections a
  haveI := (L.refineTo R).finite_h1 a
  have h := LinearMap.finrank_le_finrank_of_surjective (L.refine_onto R)
  have k := LinearMap.finrank_le_finrank_of_injective (L.refine_injective R)
  unfold lowEuler
  omega

end Line

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
