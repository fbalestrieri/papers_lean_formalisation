import ConjectureE.GeometricCohomology.MayerVietoris

/-! # Maximal extension over a Noetherian scheme -/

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

/-- Realise a union using two given open immersions. -/
theorem union_opens (j : X ⟶ Y) [IsOpenImmersion j] (v : S ⟶ Y) [IsOpenImmersion v] :
    ∃ (T : Scheme.{0}) (a : X ⟶ T) (b : S ⟶ T) (e : T ⟶ Y),
      IsOpenImmersion a ∧ IsOpenImmersion b ∧ IsOpenImmersion e ∧
      a ≫ e = j ∧ b ≫ e = v ∧
      ∀ t : T, t ∈ Set.range a ∨ t ∈ Set.range b := by
  let W := j.opensRange ⊔ v.opensRange
  have ha : Set.range j ⊆ Set.range W.ι := by rw [W.range_ι]; exact le_sup_left
  have hb : Set.range v ⊆ Set.range W.ι := by rw [W.range_ι]; exact le_sup_right
  let a := IsOpenImmersion.lift W.ι j ha
  let b := IsOpenImmersion.lift W.ι v hb
  have ea : a ≫ W.ι = j := IsOpenImmersion.lift_fac ..
  have eb : b ≫ W.ι = v := IsOpenImmersion.lift_fac ..
  haveI : IsOpenImmersion (a ≫ W.ι) := ea.symm ▸ ‹IsOpenImmersion j›
  haveI : IsOpenImmersion (b ≫ W.ι) := eb.symm ▸ ‹IsOpenImmersion v›
  refine ⟨W, a, b, W.ι, IsOpenImmersion.of_comp a W.ι, IsOpenImmersion.of_comp b W.ι,
    inferInstance, ea, eb, fun t => ?_⟩
  rcases t.property with h | h
  · obtain ⟨x, hx⟩ := Scheme.Hom.mem_opensRange.mp h
    exact Or.inl ⟨x, W.ι.isOpenEmbedding.injective
      ((congrArg (fun u : X ⟶ Y => u x) ea).trans hx)⟩
  · obtain ⟨x, hx⟩ := Scheme.Hom.mem_opensRange.mp h
    exact Or.inr ⟨x, W.ι.isOpenEmbedding.injective
      ((congrArg (fun u : S ⟶ Y => u x) eb).trans hx)⟩

abbrev Test (f : X ⟶ Y) [IsOpenImmersion f] : Y.Etale :=
  MorphismProperty.Over.mk ⊤ f (inferInstance : Etale f)

instance test_open (f : X ⟶ Y) [IsOpenImmersion f] :
    IsOpenImmersion (Test f).hom := ‹IsOpenImmersion f›

/-- If every partial extension can be enlarged to include any given
point, some extension occupies the entire scheme. -/
theorem maximal_extension [NoetherianSpace Y] (P : ∀ {T : Scheme.{0}}, (T ⟶ Y) → Prop)
    (j : X ⟶ Y) [IsOpenImmersion j] (hj : P j)
    (h : ∀ {T : Scheme.{0}} (f : T ⟶ Y) [IsOpenImmersion f], P f → ∀ y : Y,
      ∃ (V : Scheme.{0}) (g : V ⟶ Y), IsOpenImmersion g ∧ P g ∧
        Set.range f ⊆ Set.range g ∧ y ∈ Set.range g) :
    ∃ (T : Scheme.{0}) (f : T ⟶ Y), IsIso f ∧ P f := by
  let D : Set Y.Opens := {W | ∃ (T : Scheme.{0}) (g : T ⟶ Y) (_ : IsOpenImmersion g),
    P g ∧ W = g.opensRange}
  obtain ⟨W, ⟨T, f, hf, H, rfl⟩, hW⟩ := (wellFounded_gt (α := Y.Opens)).has_min D
    ⟨j.opensRange, X, j, inferInstance, hj, rfl⟩
  haveI : Surjective f := by
    constructor
    intro y
    obtain ⟨V, g, hg, hg', he, hy⟩ := h f H y
    have le : f.opensRange ≤ g.opensRange := he
    have eq := le.eq_or_lt.resolve_right (hW g.opensRange ⟨V,g,hg,hg',rfl⟩)
    exact (show y ∈ f.opensRange from eq.symm ▸ (show y ∈ g.opensRange from hy))
  exact ⟨T, f, (isIso_iff_isOpenImmersion_and_surjective f).mpr ⟨hf, inferInstance⟩, H⟩

end
end ConjectureE.SheafLift.Purity
