import ConjectureE.GeometricCohomology.Restriction.CoverDescent

/-! # Twists and adapted hyperplane covers -/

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

/-- A line bundle together with a second line bundle on the same cover, used for twisting. -/
structure Twist (A : Arcs M) (ι : Type) extends Line A ι where
  h : ι → ι → M → ℂ
  twist_hol : ∀ i j, Hol A (h i j) (U i ∩ U j)
  twist_self : ∀ i x, x ∈ U i → h i i x = 1
  twist_cocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    h i j x * h j k x = h i k x

namespace Twist

variable (T : Twist A ι) (j : Arrow B A)

def level (k : ℕ) : Line A ι where
  U := T.U
  opened := T.opened
  covered := T.covered
  g i l x := T.g i l x * T.h i l x ^ k
  hol i l x hx := (T.hol i l x hx).mul ((T.twist_hol i l x hx).pow k)
  self i x hx := by rw [T.self i x hx,T.twist_self i x hx,one_pow,mul_one]
  cocycle a b c x ha hb hc := by
    rw [mul_mul_mul_comm,T.cocycle a b c x ha hb hc,← mul_pow,T.twist_cocycle a b c x ha hb hc]

def pull : Twist B ι where
  toLine := T.toLine.pull j
  h i l := T.h i l ∘ j.map
  twist_hol _ _ := (T.twist_hol _ _).comp (fun y _ => j.hol y) (fun _ h => h)
  twist_self _ _ hx := T.twist_self _ _ hx
  twist_cocycle _ _ _ _ hi hk hl := T.twist_cocycle _ _ _ _ hi hk hl

def refineTo (R : Refinement T.U J) : Twist A J where
  toLine := T.toLine.refineTo R
  h i l := T.h (R.u i) (R.u l)
  twist_hol _ _ := (T.twist_hol _ _).mono (Set.inter_subset_inter (R.inside _) (R.inside _))
  twist_self _ _ hx := T.twist_self _ _ (R.inside _ hx)
  twist_cocycle _ _ _ _ hi hk hl :=
    T.twist_cocycle _ _ _ _ (R.inside _ hi) (R.inside _ hk) (R.inside _ hl)

end Twist

/-- Local defining equations on an adapted cover. The regularity, division and
extension properties will be proved in coordinates. -/
structure Adapted (T : Twist A ι) (j : Arrow B A) where
  u : ι → M → ℂ
  hol : ∀ i, Hol A (u i) (T.U i)
  transform : ∀ i k x, x ∈ T.U i → x ∈ T.U k → u i x = T.h i k x * u k x
  vanish : ∀ i y, j.map y ∈ T.U i → u i (j.map y) = 0
  regular : ∀ i x, x ∈ T.U i → ∃ᶠ y in 𝓝 x, u i y ≠ 0
  divide : ∀ i D, D ⊆ T.U i → IsOpen D → ∀ f, Hol A f D → (∀ y, j.map y ∈ D → f (j.map y) = 0) →
    ∃ g, Hol A g D ∧ ∀ x ∈ D, f x = u i x * g x
  extend : ∀ i f, Hol B f (j.map ⁻¹' T.U i) →
    ∃ g, Hol A g (T.U i) ∧ ∀ y, j.map y ∈ T.U i → g (j.map y) = f y

namespace Adapted

variable {T : Twist A ι} {j : Arrow B A} (D : Adapted T j) {k : ℕ}

theorem cancel {i : ι} (hi : x ∈ T.U i) {f g : M → ℂ}
    (hf : HolAt A f x) (hg : HolAt A g x)
    (h : ∀ᶠ y in 𝓝 x, D.u i y * f y = D.u i y * g y) : f x = g x :=
  tendsto_nhds_unique_of_frequently_eq hf.cont hg.cont
    (((D.regular i x hi).and_eventually h).mono fun _ hy => mul_left_cancel₀ hy.1 hy.2)

theorem shift (k : ℕ) {a b : ι} (ha : x ∈ T.U a) (hb : x ∈ T.U b) :
    (T.level (k+1)).g a b x * D.u b x = D.u a x * (T.level k).g a b x := by
  change T.g _ _ _ * T.h _ _ _ ^ (k+1) * _ = _ * (T.g _ _ _ * T.h _ _ _ ^ k)
  rw [D.transform a b x ha hb,pow_succ]
  ring

def pushSection (k : ℕ) : (T.level k).sections →ₗ[ℂ] (T.level (k+1)).sections where
  toFun s := by
    refine ⟨fun i x => D.u i x * s.val i x,
      fun i => (D.hol i).mul (s.2.1 i),fun i x hx => ?_,fun i l x hi hl => ?_⟩
    · simp [s.2.2.1 i x hx]
    dsimp only
    rw [s.2.2.2 _ _ _ hi hl,← mul_assoc,← mul_assoc,shift D k hi hl]
  map_add' s t := Subtype.ext (funext fun i => funext fun x => mul_add _ _ _)
  map_smul' a s := Subtype.ext (funext fun i => funext fun x => mul_left_comm _ _ _)

theorem push_injective (k : ℕ) : Function.Injective (D.pushSection k) := by
  intro s t h
  refine Line.section_ext fun i x hx => D.cancel (i := i) hx (s.2.1 _ _ hx) (t.2.1 _ _ hx) ?_
  exact Eventually.of_forall fun y => congrArg (fun z => z.val i y) h

def pushCycle (k : ℕ) : (T.level k).cycles →ₗ[ℂ] (T.level (k+1)).cycles where
  toFun c := by
    refine ⟨fun i l x => D.u i x * c.val i l x,
      fun i l => ((D.hol i).mono Set.inter_subset_left).mul (c.2.1 i l),?_⟩
    intro a b l x ha hb hl
    dsimp only
    rw [← c.2.2 _ _ _ x ha hb hl,mul_add,← mul_assoc,← mul_assoc,shift D k ha hb]
  map_add' c d := Subtype.ext (funext fun i => funext fun l => funext fun x => mul_add _ _ _)
  map_smul' a c := Subtype.ext (funext fun i => funext fun l => funext fun x => mul_left_comm _ _ _)

def pushH1 (k : ℕ) : (T.level k).H1 →ₗ[ℂ] (T.level (k+1)).H1 :=
  (T.level k).boundaries.liftQ ((T.level (k+1)).classOf.comp (D.pushCycle k)) (by
    rintro c ⟨b,hb,h⟩
    refine (Line.zero_class (D.pushCycle k c)).mpr
      ⟨fun i x => D.u i x * b i x,fun i => (D.hol i).mul (hb i),?_⟩
    intro a l x ha hl
    change D.u a x * c.val a l x = _
    rw [h a l x ha hl,mul_sub,← mul_assoc,← mul_assoc,shift D k ha hl])

theorem push_class (c : (T.level k).cycles) :
    D.pushH1 k ((T.level k).classOf c) = (T.level (k+1)).classOf (D.pushCycle k c) := rfl

end Adapted

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
