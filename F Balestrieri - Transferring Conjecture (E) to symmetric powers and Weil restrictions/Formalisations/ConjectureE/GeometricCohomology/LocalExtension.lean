import ConjectureE.GeometricCohomology.AdjustKummer

/-! # Extending second Kummer cohomology by local Brauer comparisons -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Purity
open SliceTest
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace Divisor
variable {k : Type} [Field k] [CharZero k]

/-- A representative on a neighbourhood agrees in the Brauer group
after restriction to some nonempty open of the given domain. -/
def LocalExtension (i : X ⟶ Y) (hn : 0 < n) (x : H X n 2) (t : Y) : Prop :=
  ∃ (T S : Scheme.{0}) (g : T ⟶ Y) (v : S ⟶ X) (w : S ⟶ T) (c : H T n 2),
    IsOpenImmersion g ∧ IsOpenImmersion v ∧ Nonempty S ∧ t ∈ Set.range g ∧
    v ≫ i = w ≫ g ∧ kummerBrauer S n hn (rootsPullback v n 2 x) =
                 kummerBrauer S n hn (rootsPullback w n 2 c)

namespace LocalExtension
variable {i : X ⟶ Y} {hn : 0 < n} {x : H X n 2} {t : Y}

theorem mem [IsOpenImmersion i] (ht : t ∈ Set.range i) : LocalExtension i hn x t := by
  exact ⟨X, X, i, 𝟙 _, 𝟙 _, x, inferInstance, inferInstance,
    ⟨ht.choose⟩, ht, rfl, rfl⟩

theorem generalize {u : Y} (h : LocalExtension i hn x t) (hu : u ⤳ t) :
    LocalExtension i hn x u := by
  obtain ⟨T, S, g, v, w, c, hg, hv, hs, ht, h, hh⟩ := h
  exact ⟨T, S, g, v, w, c, hg, hv, hs,
    hu.mem_open g.isOpenEmbedding.isOpen_range ht, h, hh⟩

theorem of_chart (f : S ⟶ X) [IsOpenImmersion f] (g : T ⟶ Y) [IsOpenImmersion g]
    (j : S ⟶ T) (sq : f ≫ i = j ≫ g) (u : T)
    (h : LocalExtension j hn (rootsPullback f n 2 x) u) :
    LocalExtension i hn x (g u) := by
  obtain ⟨A, B, l, v, w, c, hl, hv, hb, ⟨a, ha⟩, e, hh⟩ := h
  refine ⟨A, B, l ≫ g, v ≫ f, w, c, inferInstance, inferInstance, hb,
    ⟨a, congrArg g ha⟩, ?_, ?_⟩
  · rw [Category.assoc, sq, ← Category.assoc, e, Category.assoc]
  · rwa [rootsPullback_comp, AddMonoidHom.comp_apply]

end LocalExtension

/-- It is enough to extend at the closed points of the complement.
In particular the correction on each overlap need only give agreement
of Brauer classes on a dense open. -/
theorem extend_of_local [IsIntegral Y] [NoetherianSpace Y] (p : Y ⟶ space k) [Smooth p]
    (j : X ⟶ Y) [IsOpenImmersion j] (hn : 0 < n) (x : H X n 2)
    (h : ∀ t : Y, IsClosed {t} → t ∉ Set.range j → LocalExtension j hn x t) :
    ∃ c : H Y n 2, rootsPullback j n 2 c = x := by
  let P {T : Scheme.{0}} (f : T ⟶ Y) :=
    ∃ (i : X ⟶ T) (d : H T n 2), i ≫ f = j ∧ rootsPullback i n 2 d = x
  have H₀ : P j := ⟨𝟙 _, x, Category.id_comp _, by rw [rootsPullback_id]; rfl⟩
  have hex : ∃ (T : Scheme.{0}) (f : T ⟶ Y), IsIso f ∧ P f := by
    apply maximal_extension @P j H₀
    intro T f hf hT t
    obtain ⟨i, d, hi, hd⟩ := hT
    have H₁ : LocalExtension j hn x t := by
      obtain ⟨u, hu, hc⟩ := (isClosed_closure (s := ({t} : Set Y))).exists_closed_singleton
        ⟨t, subset_closure (Set.mem_singleton t)⟩
      by_cases hj : u ∈ Set.range j
      · exact (LocalExtension.mem hj).generalize (specializes_iff_mem_closure.mpr hu)
      exact (h u hc hj).generalize (specializes_iff_mem_closure.mpr hu)
    obtain ⟨A, S, g, v, w, y, hg, hv, hs, ⟨u, hu⟩, e, hy⟩ := H₁
    haveI : IsOpenImmersion (i ≫ f) := by rw [hi]; infer_instance
    haveI := IsOpenImmersion.of_comp i f
    haveI : Nonempty A := Nonempty.map w hs
    haveI := isIntegral_of_isOpenImmersion g
    haveI := g.isOpenEmbedding.isInducing.noetherianSpace
    obtain ⟨B, a, b, l, ha, hb, hl, ea, eb, hc⟩ := union_opens f g
    obtain ⟨c, h'⟩ := glue_brauer (g ≫ p) a b hc hn d y (v ≫ i) w
      (by rw [← cancel_mono l, Category.assoc, ea, Category.assoc, hi, e, Category.assoc, eb])
      (by rwa [rootsPullback_comp, AddMonoidHom.comp_apply, hd])
    refine ⟨B, l, hl, ⟨i ≫ a, c, by rw [Category.assoc, ea, hi],
      by rw [rootsPullback_comp, AddMonoidHom.comp_apply, h', hd]⟩, ?_, ?_⟩
    · rw [← ea]
      rintro _ ⟨z, rfl⟩
      exact ⟨a z, rfl⟩
    · exact ⟨b u, (congrArg (fun r : A ⟶ Y => r u) eb).trans hu⟩
  obtain ⟨T, f, hf, i, d, hi, hd⟩ := hex
  refine ⟨rootsPullback (inv f) n 2 d, ?_⟩
  rw [← AddMonoidHom.comp_apply, ← rootsPullback_comp, ← hi, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, hd]

end
end ConjectureE.SheafLift.Purity
