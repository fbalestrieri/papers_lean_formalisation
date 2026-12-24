import ConjectureE.ComparisonTheory.CurveParameter
import ConjectureE.ComparisonTheory.CurveOpen

/-! # Forcing divisible ramification over finitely many marked points -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision Lefschetz
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

open AlgebraicGeometry CategoryTheory.Limits ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification Lefschetz.Analytic

variable {X Y S T U V W : Scheme.{0}} {p : X ⟶ Spec CField}
    {q : Y ⟶ Spec CField} {m n : ℕ}

def Powered {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (n : ℕ) (x : B) : Prop :=
  ∃ (D : OpenPartialHomeomorph B ℂ), x ∈ D.source ∧ D x = 0 ∧
    ∃ t : A → ℂ, Continuous t ∧ ∀ z, D (f z) = t z ^ n

theorem Powered.precomp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A → B} {x : B} (h : Powered f n x) {g : C → A}
    (hg : Continuous g) : Powered (f ∘ g) n x := by
  obtain ⟨D,h₁,h₂,t,ht,he⟩ := h
  exact ⟨D,h₁,h₂,t ∘ g,ht.comp hg,fun z => he (g z)⟩

abbrev mapOver (p : X ⟶ Spec CField) (f : Y ⟶ X) : Pt (f ≫ p) → Pt p :=
  overMap f rfl

theorem Powered.further {f : Y ⟶ X} {k : T ⟶ X} {x : Pt p}
    (h : Powered (mapOver p f) n x) (g : T ⟶ Y) (hg : g ≫ f = k) :
    Powered (mapOver p k) n x := by
  have he : g ≫ f ≫ p = k ≫ p := by rw [← Category.assoc,hg]
  have hw : mapOver p k = mapOver p f ∘ overMap g he := by
    funext y
    apply Subtype.ext
    change morphism y ≫ k = (morphism y ≫ g) ≫ f
    rw [Category.assoc,hg]
  rw [hw]
  exact h.precomp (overMap_continuous g he)

theorem power_one (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 1 p]
    [AlgebraicGeometry.IsIntegral X] (x : Pt p) (hn : 0 < n) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), Etale f ∧ Nonempty Y ∧ Powered (mapOver p f) n x := by
  obtain ⟨A,a,c,s,D,ha,hc,hD,he,H,u,hu⟩ := chart_regular p x
  obtain ⟨B,b,t,y,hb,_,_,_,ht⟩ :=
    root_fraction c u 1 s (by rw [map_one];exact one_ne_zero) hu hn
  rw [map_one,one_mul] at ht
  let f := sp b ≫ a
  refine ⟨Spec B,f,inferInstance,⟨sp y (IsLocalRing.closedPoint ℂ)⟩,D,hD,he,?_⟩
  have hf : f ≫ p = sp (b.comp c) := by unfold f;rw [Category.assoc,hc,sp_comp]
  obtain ⟨v,hv,hv'⟩ := affine_function _ hf t
  refine ⟨v,hv,?_⟩
  intro z
  have hg : sp b ≫ sp c = f ≫ p := by rw [sp_comp,hf]
  let w := overMap (sp b) hg z
  have hw : mapOver p f z = overMap a hc w := Subtype.ext (Category.assoc _ _ _).symm
  obtain ⟨d,hd,hd'⟩ := hv' z
  have hdw : morphism w = sp (d.comp b) := by
    change morphism z ≫ sp b = _
    rw [hd,sp_comp]
  rw [hw,H,scalar_eq c s w _ hdw,hd',RingHom.comp_apply,← ht,map_pow]

theorem power_finite (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 1 p]
    [AlgebraicGeometry.IsIntegral X] (j : Y ⟶ X) [Etale j] [Nonempty Y]
    (M : Set (Pt p)) (h : M.Finite) (hn : 0 < n) :
    ∃ (T : Scheme.{0}) (f : T ⟶ Y), Etale f ∧ Nonempty T ∧
      ∀ x ∈ M, Powered (mapOver p (f ≫ j)) n x := by
  induction M,h using Set.Finite.induction_on with
  | empty => exact ⟨Y,𝟙 Y,inferInstance,inferInstance,fun _ e => False.elim e⟩
  | @insert x M _ _ ih =>
    obtain ⟨T,f,hf,ht,H⟩ := ih
    obtain ⟨U,g,hg,hu,G⟩ := power_one p x hn
    let a := pullback.fst (f ≫ j) g
    let b := pullback.snd (f ≫ j) g
    refine ⟨_,a ≫ f,inferInstance,common_point (f ≫ j) g,?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact G.further b (pullback.condition.symm.trans (Category.assoc ..).symm)
    exact (H z hz).further a (Category.assoc ..).symm

theorem power_cover (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 1 p]
    [AlgebraicGeometry.IsIntegral X] [QuasiCompact p] (j : Y ⟶ X)
    [IsOpenImmersion j] [Nonempty Y] (hn : 0 < n) :
    ∃ (T : Scheme.{0}) (f : T ⟶ Y), Etale f ∧ IsAffine T ∧ AlgebraicGeometry.IsIntegral T ∧
      ∀ x ∉ Set.range (mapOver p j), Powered (mapOver p (f ≫ j)) n x := by
  haveI := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨T,f,hf,ht,H⟩ := power_finite p j (Set.range (mapOver p j))ᶜ (finite_holes p j rfl) hn
  obtain ⟨Z,g,hg,hz,hz'⟩ := affine_refine (j ≫ p) f
  exact ⟨Z,g ≫ f,inferInstance,hz,hz',fun x h => (H x h).further g (Category.assoc ..).symm⟩

end
end ConjectureE.ComparisonTheory.Curve
