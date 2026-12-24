import ConjectureE.GeometricCohomology.Restriction.CompactTrim

/-! # Čech cohomology in degrees zero and one -/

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

variable (L) in
def sections : Submodule ℂ (ι → M → ℂ) where
  carrier := {f | (∀ i, Hol A (f i) (L.U i)) ∧ (∀ i x, x ∉ L.U i → f i x = 0) ∧
    ∀ i j x, x ∈ L.U i → x ∈ L.U j → f i x = L.g i j x * f j x}
  add_mem' {f g} h k := by
    refine ⟨fun i => (h.1 i).add (k.1 i),fun i x hx => ?_,fun i j x hi hj => ?_⟩
    · simp [h.2.1 i x hx,k.2.1 i x hx]
    simp only [Pi.add_apply,mul_add,h.2.2 i j x hi hj,k.2.2 i j x hi hj]
  smul_mem' a f h := by
    refine ⟨fun i => (h.1 i).smul a,fun i x hx => ?_,fun i j x hi hj => ?_⟩
    · simp [h.2.1 i x hx]
    simp only [Pi.smul_apply,smul_eq_mul,h.2.2 i j x hi hj]
    ring
  zero_mem' := ⟨fun _ => hol_const 0,fun _ _ _ => rfl,fun _ _ _ _ _ => by simp⟩

theorem section_ext {s t : L.sections} (h : ∀ i x, x ∈ L.U i → s.val i x = t.val i x) :
    s = t := by
  refine Subtype.ext (funext fun i => funext fun x => ?_)
  by_cases hx : x ∈ L.U i
  · exact h i x hx
  exact (s.2.2.1 i x hx).trans (t.2.2.1 i x hx).symm

variable (L) in
def cycles : Submodule ℂ (ι → ι → M → ℂ) where
  carrier := {c | (∀ i j, Hol A (c i j) (L.U i ∩ L.U j)) ∧
    ∀ i j k x, x ∈ L.U i → x ∈ L.U j → x ∈ L.U k →
      c i j x + L.g i j x * c j k x = c i k x}
  add_mem' {c d} h k := by
    refine ⟨fun i j => (h.1 i j).add (k.1 i j),fun i j l x hi hj hl => ?_⟩
    simp only [Pi.add_apply,← h.2 i j l x hi hj hl,← k.2 i j l x hi hj hl]
    ring
  smul_mem' a c h := by
    refine ⟨fun i j => (h.1 i j).smul a,fun i j k x hi hj hk => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← h.2 i j k x hi hj hk]
    ring
  zero_mem' := ⟨fun _ _ => hol_const 0,fun _ _ _ _ _ _ _ => by simp⟩

variable (L) in
def boundaries : Submodule ℂ L.cycles where
  carrier := {c | ∃ b : ι → M → ℂ, (∀ i, Hol A (b i) (L.U i)) ∧ ∀ i j x,
    x ∈ L.U i → x ∈ L.U j → c.val i j x = b i x - L.g i j x * b j x}
  add_mem' := by
    rintro c d ⟨b,hb,h⟩ ⟨a,ha,k⟩
    refine ⟨b + a,fun i => (hb i).add (ha i),fun i j x hi hj => ?_⟩
    simp only [Submodule.coe_add,Pi.add_apply,h i j x hi hj,k i j x hi hj]
    ring
  smul_mem' := by
    rintro r c ⟨b,hb,h⟩
    refine ⟨r • b,fun i => (hb i).smul r,fun i j x hi hj => ?_⟩
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,h i j x hi hj]
    ring
  zero_mem' := ⟨0,fun _ => hol_const 0,fun _ _ _ _ _ => by simp⟩

abbrev H1 (L : Line A ι) := L.cycles ⧸ L.boundaries

def classOf (L : Line A ι) : L.cycles →ₗ[ℂ] L.H1 := L.boundaries.mkQ

theorem zero_class (c : L.cycles) : L.classOf c = 0 ↔ c ∈ L.boundaries :=
  Submodule.Quotient.mk_eq_zero L.boundaries

theorem class_onto (L : Line A ι) : Function.Surjective L.classOf := L.boundaries.mkQ_surjective

variable (Q) in
def compactCycle (c : L.cycles) : Q.cycles :=
  Q.ofFunctions (fun i j => c.val (v i) (v j))
    (fun i j => ((c.2.1 _ _).mono (Q.overlap i j)).continuousOn)
    (fun i j => (c.2.1 _ _).mono (interior_subset.trans (Q.overlap i j)))
    (fun i j k x hi hj hk =>
      c.2.2 _ _ _ x (Q.inside i hi) (Q.inside j hj) (Q.inside k hk))

theorem compact_entry (c : L.cycles) {i j : J} (hi : x ∈ Q.K i) (hj : x ∈ Q.K j) :
    Blocks.entry (compactCycle Q c) i j x = c.val (v i) (v j) x :=
  Blocks.ofFunctions_entry hi hj

variable (Q) in
def compactMap : L.cycles →ₗ[ℂ] Q.cycles where
  toFun := compactCycle Q
  map_add' c d := by
    refine Blocks.cycles_ext fun i j x hi hj => ?_
    rw [Blocks.entry_add _ _ hi hj,compact_entry _ hi hj,compact_entry _ hi hj,compact_entry _ hi hj]
    rfl
  map_smul' a c := by
    refine Blocks.cycles_ext fun i j x hi hj => ?_
    rw [RingHom.id_apply,Blocks.entry_smul _ _ hi hj,compact_entry _ hi hj,compact_entry _ hi hj]
    rfl

theorem compact_kernel [T2Space M] [Fintype J] (c : L.cycles) (s : Q.Cozero)
    (h : Q.delta s = compactMap Q c) : L.classOf c = 0 := by
  choose i hi using Q.covered
  let f (a : ι) (j : J) (x : M) := c.val a (v j) x + L.g a (v j) x * space.ev (s j) x
  have E (a j k x) (hx : x ∈ L.U a) (hj : x ∈ interior (Q.K j)) (hk : x ∈ interior (Q.K k)) :
      f a j x = f a k x := by
    have hc := Blocks.delta_entry s (interior_subset hj) (interior_subset hk)
    rw [h] at hc
    change Blocks.entry (compactCycle Q c) j k x = _ at hc
    rw [compact_entry _ (interior_subset hj) (interior_subset hk)] at hc
    have hj' := Q.inside_open _ hj
    have hk' := Q.inside_open _ hk
    dsimp [f]
    rw [← c.2.2 _ _ _ _ hx hj' hk',hc,mul_sub,← mul_assoc,L.cocycle _ _ _ x hx hj' hk']
    ring
  refine (zero_class c).mpr ⟨fun a x => f a (i x) x,?_,?_⟩
  · intro a x hx
    have hs := Q.inside_open _ (hi x)
    refine ((c.2.1 a _ x ⟨hx,hs⟩).add ((L.hol _ _ x ⟨hx,hs⟩).mul
      (space.hol (s _) x (hi x)))).congr ?_
    filter_upwards [(L.opened _).mem_nhds hx,isOpen_interior.mem_nhds (hi x)] with y hy hy'
    exact E a _ _ _ hy hy' (hi y)
  intro a b x ha hb
  have hk := Q.inside_open _ (hi x)
  dsimp [f]
  rw [← c.2.2 a b _ x ha hb hk,mul_add,← mul_assoc,L.cocycle a b _ x ha hb hk]
  ring

end Line

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
