import ConjectureE.GeometricCohomology.Restriction.FiniteSections

/-! # Pullback and refinement of analytic line bundles -/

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

structure Arrow (B : Arcs N) (A : Arcs M) where
  map : N → M
  hol : ∀ y, MapAt B A map y

theorem Arrow.cont (j : Arrow B A) : Continuous j.map :=
  continuous_iff_continuousAt.mpr fun y => (j.hol y).cont

structure Refinement (U : ι → Set M) (J : Type) where
  V : J → Set M
  opened : ∀ i, IsOpen (V i)
  covered : ∀ x, ∃ i, x ∈ V i
  u : J → ι
  inside : ∀ i, V i ⊆ U (u i)

namespace Line

variable (L : Line A ι) (j : Arrow B A) (R : Refinement L.U J)

def pull : Line B ι where
  U i := j.map ⁻¹' L.U i
  opened _ := (L.opened _).preimage j.cont
  covered y := L.covered (j.map y)
  g i k := L.g i k ∘ j.map
  hol _ _ := (L.hol _ _).comp (fun y _ => j.hol y) (fun _ h => h)
  self i y h := L.self i (j.map y) h
  cocycle i k l y hi hk hl := L.cocycle i k l (j.map y) hi hk hl

def refineTo : Line A J where
  U := R.V
  opened := R.opened
  covered := R.covered
  g i k := L.g (R.u i) (R.u k)
  hol _ _ := (L.hol _ _).mono (Set.inter_subset_inter (R.inside _) (R.inside _))
  self i x h := L.self _ x (R.inside i h)
  cocycle i k l x hi hk hl := L.cocycle _ _ _ x (R.inside i hi) (R.inside k hk) (R.inside l hl)

def pullSection : L.sections →ₗ[ℂ] (L.pull j).sections where
  toFun s := ⟨fun i => s.val i ∘ j.map,fun i =>
    (s.2.1 i).comp (fun y _ => j.hol y) (fun _ h => h),
    fun _ _ h => s.2.2.1 _ _ h,fun _ _ _ hi hk => s.2.2.2 _ _ _ hi hk⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullCycle : L.cycles →ₗ[ℂ] (L.pull j).cycles where
  toFun c := ⟨fun i k => c.val i k ∘ j.map,fun i k =>
    (c.2.1 i k).comp (fun y _ => j.hol y) (fun _ h => h),
    fun _ _ _ _ hi hk hl => c.2.2 _ _ _ _ hi hk hl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullH1 : L.H1 →ₗ[ℂ] (L.pull j).H1 :=
  L.boundaries.liftQ ((L.pull j).classOf.comp (L.pullCycle j)) (by
    rintro c ⟨b,hb,h⟩
    exact (zero_class _).mpr ⟨fun i => b i ∘ j.map,
      fun i => (hb _).comp (fun y _ => j.hol y) (fun _ h => h),
      fun i k y hi hk => h _ _ _ hi hk⟩)

theorem pull_class (c : L.cycles) :
    L.pullH1 j (L.classOf c) = (L.pull j).classOf (L.pullCycle j c) := rfl

def refineCycle : L.cycles →ₗ[ℂ] (L.refineTo R).cycles where
  toFun c := ⟨fun i k => c.val (R.u i) (R.u k),
    fun _ _ => (c.2.1 _ _).mono (Set.inter_subset_inter (R.inside _) (R.inside _)),
    fun _ _ _ _ hi hk hl => c.2.2 _ _ _ _ (R.inside _ hi) (R.inside _ hk) (R.inside _ hl)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def refineH1 : L.H1 →ₗ[ℂ] (L.refineTo R).H1 :=
  L.boundaries.liftQ ((L.refineTo R).classOf.comp (L.refineCycle R)) (by
    rintro c ⟨b,hb,h⟩
    exact (zero_class _).mpr ⟨fun i => b (R.u i),fun i => (hb _).mono (R.inside _),
      fun i k x hi hk => h _ _ _ (R.inside _ hi) (R.inside _ hk)⟩)

theorem refine_injective : Function.Injective (L.refineH1 R) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  obtain ⟨c,rfl⟩ := L.class_onto t
  change (L.refineTo R).classOf (L.refineCycle R c) = 0 at ht
  obtain ⟨b,hb,h⟩ := (zero_class _).mp ht
  choose i hi using R.covered
  let f (a : ι) (k : J) (x : M) := c.val a (R.u k) x + L.g a (R.u k) x * b k x
  have E (a j k x) (hx : x ∈ L.U a) (hj : x ∈ R.V j) (hk : x ∈ R.V k) :
      f a j x = f a k x := by
    have hc : c.val (R.u j) (R.u k) x = b j x - L.g (R.u j) (R.u k) x * b k x :=
      h _ _ _ hj hk
    have hj' := R.inside _ hj
    have hk' := R.inside _ hk
    dsimp [f]
    rw [← c.2.2 _ _ _ _ hx hj' hk',hc,mul_sub,← mul_assoc,L.cocycle _ _ _ x hx hj' hk']
    ring
  refine (zero_class c).mpr ⟨fun a x => f a (i x) x,?_,?_⟩
  · intro a x hx
    have hs := R.inside _ (hi x)
    refine ((c.2.1 a _ x ⟨hx,hs⟩).add ((L.hol _ _ x ⟨hx,hs⟩).mul (hb _ x (hi x)))).congr ?_
    filter_upwards [(L.opened _).mem_nhds hx,(R.opened _).mem_nhds (hi x)] with y hy hy'
    exact E a _ _ _ hy hy' (hi y)
  intro a d x ha hd
  have hk := R.inside _ (hi x)
  dsimp [f]
  rw [← c.2.2 a d _ x ha hd hk,mul_add,← mul_assoc,L.cocycle a d _ x ha hd hk]
  ring

end Line

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
