import ConjectureE.ComparisonTheory.TransferContinue

/-! # The branched transfer and its splitting formula -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

universe u v w
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace System

variable {A : System.{u} X} {B : System.{v} Y} {C : System.{w} Z} {π : X → Y}

namespace FiniteMap

variable (h : FiniteMap π) {K : Type} [AddCommGroup K]

open Jet.Meridian

variable {j : Z → Y}

variable [T2Space X] (l : RegularLocus π j) (K : Type) [AddCommGroup K]

def value (s : X → K) (y : Y) : K := (h.exists_trace l y s).choose

theorem value_spec (s : X → K) (y : Y) : h.At j y s (value h l K s y) :=
  (h.exists_trace l y s).choose_spec

def trace : Trace π (constant X K) (constant Y K) where
  raw := AddMonoidHom.mk' (value h l K) (fun s t => funext fun y =>
    At.unique l (value_spec h l K _ y) ((value_spec h l K s y).add (value_spec h l K t y)))
  fibre y s t he :=
    At.unique l ((value_spec h l K s y).congr he) (value_spec h l K t y)
  reg := by
    intro y s hs
    filter_upwards [(value_spec h l K s y).regular hs] with z hz
    exact At.unique l (value_spec h l K s z) hz

theorem trace_sum (s : X → K) {y : Y} (hy : y ∈ Set.range j) :
    (trace h l K).raw s y = h.sum y s := by
  obtain ⟨u,hu,hu'⟩ := value_spec h l K s y
  exact ((hu'.self_of_nhds hy).symm.trans (h.sum_eq y u s
    (fun x hx => (hu x hx).self_of_nhds)))

variable {T ι : Type} [TopologicalSpace T] [Fintype ι]
    {g : T → Y} {f : ι → T → X} (hg : Continuous g) (hf : ∀ i, Continuous (f i))

theorem trace_split (e : ∀ i z, π (f i z) = g z) (hj : ∀ z, g z ∈ Set.range j)
    (hb : ∀ z, Function.Bijective (fun i => (⟨f i z,e i z⟩ : Fibre π (g z))))
    (n : ℕ) (s : (constant X K).H n) :
    (constantMap hg (AddMonoidHom.id K)).map hg n ((trace h l K).map h n s) =
      ∑ i, (constantMap (hf i) (AddMonoidHom.id K)).map (hf i) n s := by
  apply Trace.split_map h _ _ _ hg hf e
  intro t
  funext z
  rw [Finset.sum_apply]
  exact (trace_sum h l K t (hj z)).trans (sum_of_equiv h _ t (Equiv.ofBijective _ (hb z)))

end FiniteMap

end System

end Godement
end
end ConjectureE.GeometricCohomology
