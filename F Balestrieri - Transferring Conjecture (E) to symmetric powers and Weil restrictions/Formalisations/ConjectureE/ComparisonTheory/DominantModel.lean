import ConjectureE.ComparisonTheory.CurveModel

/-! # A dominant model by restriction to the schematic image -/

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

variable {a : S ⟶ B} {t : X ⟶ S}

theorem Model.refine_along (M : Model a t) [IsAffine T] (i : T ⟶ M.T)
    [LocallyOfFiniteType i] (u : B ⟶ T) [IsDominant u] (hu : u ≫ i = M.i) [IsIntegral T] :
    ∃ M' : Model a t, IsIntegral M'.T ∧ IsDominant M'.i := by
  let d := pullback.fst M.b i
  let c := pullback.snd M.b i
  have H := IsPullback.of_hasPullback M.b i
  have h : IsPullback M.j a M.b (u ≫ i) := by rw [hu]; exact M.base
  obtain ⟨j,hj,hj'⟩ := split_square H h
  have b : IsPullback M.l t M.r (j ≫ d) := by rw [hj']; exact M.total
  let w := pullback.snd M.r d
  obtain ⟨l,hl,_⟩ := split_square (IsPullback.of_hasPullback M.r d) b
  haveI : IsAffine (pullback M.b i) := .of_isPullback H
  haveI : IsAffine (pullback M.r d) := .of_isPullback (.of_hasPullback ..)
  refine ⟨{ T := T, p := i ≫ M.p, D := pullback M.b i, b := c, v := d ≫ M.v,
            cart := H.flip.paste_vert M.cart,
            Y := pullback M.r d, r := w, i := u, j := j, l := l,
            base := hj, total := hl },?_,?_⟩
  · exact ‹IsIntegral T›
  · exact ‹IsDominant u›

theorem Model.dominant [IsAffine B] [IsIntegral B] (M : Model a t) :
    ∃ M' : Model a t, IsIntegral M'.T ∧ IsDominant M'.i := by
  haveI : IsAffineHom M.i := isAffineHom_of_isAffine M.i
  haveI := CurveMap.integral_image M.i
  haveI := isAffine_of_isAffineHom M.i.imageι
  exact M.refine_along M.i.imageι M.i.toImage M.i.toImage_imageι

end
end ConjectureE.ComparisonTheory.Curves
