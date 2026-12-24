import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Holomorphic functions tested on analytic arcs -/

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

/-- Analytic arc germs. Both conditions make sense without choosing an atlas. -/
structure Arcs (M : Type) [TopologicalSpace M] where
  good : (ℂ → M) → ℂ → Prop
  cont : ∀ {c z}, good c z → ContinuousAt c z
  nearby : ∀ {c z}, good c z → ∀ᶠ w in 𝓝 z, good c w
  congr : ∀ {c d z}, good c z → c =ᶠ[𝓝 z] d → good d z

def eucl (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] : Arcs E :=
  ⟨AnalyticAt ℂ,fun h => h.continuousAt,fun h => h.eventually_analyticAt,fun h => h.congr⟩

/-- A continuous germ which sends each analytic arc to an analytic arc. -/
structure MapAt (A : Arcs M) (B : Arcs N) (f : M → N) (x : M) : Prop where
  cont : ContinuousAt f x
  arc : ∀ {c : ℂ → M} {z : ℂ}, A.good c z → c z = x → B.good (f ∘ c) z

variable {A : Arcs M} {B : Arcs N} {C : Arcs P}

theorem MapAt.comp {f : M → N} {g : N → P} (hg : MapAt B C g (f x))
    (hf : MapAt A B f x) : MapAt A C (g ∘ f) x :=
  ⟨hg.cont.comp hf.cont,fun hc h => hg.arc (hf.arc hc h) (congrArg f h)⟩

theorem MapAt.congr {f g : M → N} (hf : MapAt A B f x) (h : f =ᶠ[𝓝 x] g) :
    MapAt A B g x := by
  refine ⟨hf.cont.congr h,?_⟩
  rintro c z hc rfl
  exact B.congr (hf.arc hc rfl) (h.comp_tendsto (A.cont hc))

theorem mapAt_analytic [CompleteSpace E] [CompleteSpace F] {f : E → F} {x : E}
    (h : AnalyticAt ℂ f x) : MapAt (eucl E) (eucl F) f x := by
  refine ⟨h.continuousAt,?_⟩
  rintro c z hc rfl
  exact h.comp hc

abbrev HolAt (A : Arcs M) (f : M → ℂ) (x : M) := MapAt A (eucl ℂ) f x

def Hol (A : Arcs M) (f : M → ℂ) (s : Set M) : Prop :=
  ∀ x ∈ s, HolAt A f x

variable {f g : M → ℂ}

theorem HolAt.analytic (h : HolAt A f x) {c z} (hc : A.good c z) (he : c z = x) :
    AnalyticAt ℂ (f ∘ c) z := h.arc hc he

theorem holAt_const (a : ℂ) : HolAt A (fun _ => a) x :=
  ⟨continuousAt_const,fun _ _ => analyticAt_const⟩

theorem HolAt.add (h : HolAt A f x) (k : HolAt A g x) :
    HolAt A (fun y => f y + g y) x :=
  ⟨h.cont.add k.cont,fun hc he => (h.analytic hc he).add (k.analytic hc he)⟩

theorem HolAt.sub (h : HolAt A f x) (k : HolAt A g x) :
    HolAt A (fun y => f y - g y) x :=
  ⟨h.cont.sub k.cont,fun hc he => (h.analytic hc he).sub (k.analytic hc he)⟩

theorem HolAt.neg (h : HolAt A f x) : HolAt A (fun y => -f y) x :=
  ⟨h.cont.neg,fun hc he => (h.analytic hc he).neg⟩

theorem HolAt.mul (h : HolAt A f x) (k : HolAt A g x) :
    HolAt A (fun y => f y * g y) x :=
  ⟨h.cont.mul k.cont,fun hc he => (h.analytic hc he).mul (k.analytic hc he)⟩

theorem HolAt.div (h : HolAt A f x) (k : HolAt A g x) (hx : g x ≠ 0) :
    HolAt A (fun y => f y / g y) x := by
  refine ⟨h.cont.div k.cont hx,?_⟩
  rintro c z hc rfl
  exact (h.analytic hc rfl).div (k.analytic hc rfl) hx

theorem HolAt.pow (h : HolAt A f x) (n : ℕ) : HolAt A (fun y => f y ^ n) x :=
  ⟨h.cont.pow _,fun hc he => (h.analytic hc he).pow _⟩

theorem Hol.mono (h : Hol A f s) (i : t ⊆ s) : Hol A f t := fun _ hx => h _ (i hx)

theorem Hol.continuousOn (h : Hol A f s) : ContinuousOn f s :=
  fun _ hx => (h _ hx).cont.continuousWithinAt

theorem Hol.congr (h : Hol A f s) (hs : IsOpen s) (he : Set.EqOn f g s) : Hol A g s :=
  fun x hx => (h x hx).congr ((hs.eventually_mem hx).mono fun _ hy => he hy)

theorem Hol.comp {f : M → N} {g : N → ℂ} {U : Set N} (hg : Hol B g U)
    (hf : ∀ x ∈ s, MapAt A B f x) (hi : Set.MapsTo f s U) : Hol A (g ∘ f) s :=
  fun x hx => (hg _ (hi hx)).comp (hf x hx)

theorem Hol.add (h : Hol A f s) (k : Hol A g s) : Hol A (f + g) s :=
  fun x hx => (h x hx).add (k x hx)

theorem Hol.sub (h : Hol A f s) (k : Hol A g s) : Hol A (f - g) s :=
  fun x hx => (h x hx).sub (k x hx)

theorem Hol.mul (h : Hol A f s) (k : Hol A g s) : Hol A (f * g) s :=
  fun x hx => (h x hx).mul (k x hx)

theorem Hol.smul (h : Hol A f s) (c : ℂ) : Hol A (c • f) s :=
  fun x hx => (holAt_const c).mul (h x hx)

theorem hol_const (a : ℂ) : Hol A (fun _ => a) s := fun _ _ => holAt_const _

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
