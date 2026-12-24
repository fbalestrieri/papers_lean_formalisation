import ConjectureE.ComparisonTheory.GoodChart

/-! # Successive base changes along affine maps -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.ComparisonTheory.Curves
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}}
    {A R C : Type} [CommRing A] [CommRing R] [CommRing C] {k : Type} [Field k]
open TopologicalSpace

open Spread
variable {Ω : Type} [Field Ω] {E P M N H F G : Scheme.{0}}

theorem line_restrict {p : B ⟶ space Ω} {a : S ⟶ B} {v : S ⟶ space (Polynomial Ω)}
    {p₀ : T ⟶ space k} {a₀ : D ⟶ T} {v₀ : D ⟶ space (Polynomial k)}
    (H : IsPullback a v p (line Ω)) (H₀ : IsPullback a₀ v₀ p₀ (line k))
    {i : B ⟶ T} {s : space Ω ⟶ space k} (he : i ≫ p₀ = p ≫ s) :
    ∃ j : S ⟶ D, IsPullback j a a₀ i := by
  obtain ⟨V,hV⟩ := line_square s
  have hh := H.paste_vert hV
  rw [← he] at hh
  exact ⟨_,(hh.of_bot' H₀).flip⟩

/-- Factor the upper two horizontal arrows of a Cartesian rectangle.
The upper composite is retained, even though its factor was not given. -/
theorem split_square {i : T ⟶ B} {u : D ⟶ S} {b : D ⟶ T} {a : S ⟶ B}
    (h : IsPullback u b a i)
    {w : Y ⟶ T} {l : X ⟶ S} {g : X ⟶ Y} (H : IsPullback l g a (w ≫ i)) :
    ∃ m : X ⟶ D, IsPullback m g b w ∧ m ≫ u = l :=
  ⟨_,H.of_right' h,h.lift_fst ..⟩

theorem line_ft {p : B ⟶ space k} {a : S ⟶ B} {v : S ⟶ space (Polynomial k)}
    (H : IsPullback a v p (line k)) : Smooth a :=
  MorphismProperty.of_isPullback H.flip (poly_smooth k)

/-- A finite type model together with the coordinate and both
Cartesian squares. The horizontal map on the base need not be dominant yet. -/
structure Model (a : S ⟶ B) (t : X ⟶ S) where
  T : Scheme.{0}
  [aff : IsAffine T]
  p : T ⟶ space ℚ
  [ft : LocallyOfFiniteType p]
  D : Scheme.{0}
  b : D ⟶ T
  v : D ⟶ space (Polynomial ℚ)
  cart : IsPullback b v p (line ℚ)
  Y : Scheme.{0}
  [affine : IsAffine Y]
  r : Y ⟶ D
  [finiteType : LocallyOfFiniteType r]
  i : B ⟶ T
  j : S ⟶ D
  l : X ⟶ Y
  base : IsPullback j a b i
  total : IsPullback l t r j

attribute [instance] Model.aff Model.ft Model.affine Model.finiteType

variable {a : S ⟶ B} {t : X ⟶ S}

theorem Model.square (M : Model a t) : IsPullback M.l (t ≫ a) (M.r ≫ M.b) M.i :=
  M.total.paste_vert M.base

instance Model.line_aff (M : Model a t) : IsAffine M.D := .of_isPullback M.cart

end
end ConjectureE.ComparisonTheory.Curves
