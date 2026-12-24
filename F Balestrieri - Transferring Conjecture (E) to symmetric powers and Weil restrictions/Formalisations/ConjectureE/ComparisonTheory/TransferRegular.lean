import ConjectureE.ComparisonTheory.TransferSplit

/-! # Constancy of sums over an unramified fibre -/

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

abbrev Fibre (π : X → Y) (y : Y) := ↥(π ⁻¹' {y})

def sum (h : FiniteMap π) (y : Y) (s : X → K) : K :=
  letI : Fintype (Fibre π y) := (h.finite y).fintype
  ∑ x : Fibre π y, s x.val

theorem sum_add (y : Y) (s t : X → K) : h.sum y (s+t) = h.sum y s + h.sum y t := by
  unfold sum
  simp only [Pi.add_apply,Finset.sum_add_distrib]

theorem sum_eq (y : Y) (s t : X → K) (e : ∀ x, π x = y → s x = t x) :
    h.sum y s = h.sum y t := by
  unfold sum
  exact Finset.sum_congr rfl fun x _ => e x.val x.property

theorem sum_of_equiv (y : Y) (s : X → K) {ι : Type} [Fintype ι]
    (e : ι ≃ Fibre π y) : h.sum y s = ∑ i, s (e i).val := by
  letI := (h.finite y).fintype
  exact (Fintype.sum_equiv e (fun i => s (e i).val) (fun x => s x.val) (fun _ => rfl)).symm

theorem eventual_sum [T2Space X] (y : Y) (s : X → K)
    (hl : IsLocalHomeomorphOn π (π ⁻¹' {y})) (hs : ∀ x, π x = y → ∀ᶠ z in 𝓝 x, s z = s x) :
    ∀ᶠ v in 𝓝 y, h.sum v s = h.sum y s := by
  obtain ⟨W,hw,hd⟩ := (h.finite y).t2_separation
  have H (x : Fibre π y) : ∃ U ∈ 𝓝 x.val, U ⊆ W x.val ∧
      Set.InjOn π U ∧ ∀ z ∈ U, s z = s x.val := by
    obtain ⟨e,hx,he⟩ := hl x.val x.property
    refine ⟨W x.val ∩ e.source ∩ {z | s z = s x.val},?_,
      fun _ hz => hz.1.1,?_,fun _ hz => hz.2⟩
    · exact inter_mem (inter_mem ((hw _).2.mem_nhds (hw _).1) (e.open_source.mem_nhds hx))
        (hs _ x.property)
    · apply Set.InjOn.mono (fun _ hz => hz.1.2)
      rw [he]
      exact e.injOn
  choose U hu hW hI hS using H
  haveI := (h.finite y).fintype
  have he : ∀ᶠ v in 𝓝 y, ∀ x : Fibre π y, v ∈ π '' U x := by
    apply eventually_all.mpr
    intro x
    rw [← show π x.val = y from x.property,← hl.map_nhds_eq x.property]
    exact Filter.image_mem_map (hu x)
  have hc := h.closed.eventually_nhds_fiber (p := fun z => ∃ x, z ∈ U x) y (by
    intro x hx
    filter_upwards [hu ⟨x,hx⟩] with z hz using ⟨_,hz⟩)
  filter_upwards [he,hc] with v hv hv'
  choose r hr hr' using hv
  let g : Fibre π y → Fibre π v := fun x => ⟨r x,hr' x⟩
  have hb : Function.Bijective g := by
    constructor
    · intro a b hab
      apply Subtype.ext
      by_contra hn
      have hh : r a = r b := congrArg Subtype.val hab
      exact Set.disjoint_left.mp (hd a.property b.property hn) (hW a (hr a))
        (hh.symm ▸ hW b (hr b))
    · intro z
      obtain ⟨x,hx⟩ := hv' z.val z.property
      exact ⟨x,Subtype.ext (hI x (hr x) hx ((hr' x).trans z.property.symm))⟩
  rw [h.sum_of_equiv v s (Equiv.ofBijective g hb),h.sum_of_equiv y s (Equiv.refl (Fibre π y))]
  exact Finset.sum_congr rfl fun x _ => hS x _ (hr x)

end FiniteMap

end System

end Godement
end
end ConjectureE.GeometricCohomology
