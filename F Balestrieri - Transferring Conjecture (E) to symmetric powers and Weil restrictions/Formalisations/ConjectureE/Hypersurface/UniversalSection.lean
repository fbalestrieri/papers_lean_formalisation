import ConjectureE.Hypersurface.ParameterDerivatives
import ConjectureE.GenericSmoothness.GenericSmoothness

/-! # Smoothness of the incidence variety of hypersurfaces through the marks -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hypersurface
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension

open Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

namespace Coordinates

variable {x : X} (D : Coordinates j x) (hj : j ≫ projectiveStructure k n = p) (ι : Type)

def paramChart (hj : j ≫ projectiveStructure k n = p) (ι : Type) :
    Spec (.of (MvPolynomial ι D.A)) ⟶ family ι p :=
  pullback.lift (sp (C (σ := ι)) ≫ D.a) (sp (MvPolynomial.map D.r))
    (by rw [Category.assoc,D.over_base hj]; exact (affine_square ι D.r).w)

theorem param_fst : D.paramChart hj ι ≫ first ι p = sp C ≫ D.a := pullback.lift_fst ..
theorem param_snd : D.paramChart hj ι ≫ second ι p = sp (MvPolynomial.map D.r) :=
  pullback.lift_snd ..

theorem param_square :
    IsPullback (sp (C (σ := ι))) (D.paramChart hj ι) D.a (first ι p) := by
  apply IsPullback.of_bot _ (D.param_fst hj ι).symm (.of_hasPullback p (ground ι k))
  rw [D.over_base hj,D.param_snd hj ι]
  exact affine_square _ _

instance param_open : IsOpenImmersion (D.paramChart hj ι) :=
  MorphismProperty.of_isPullback (D.param_square hj ι) (inferInstanceAs (IsOpenImmersion D.a))

theorem param_base :
    D.paramChart hj ι ≫ second ι p ≫ ground ι k = sp (C.comp D.r) := by
  rw [← Category.assoc,D.param_snd,ground,MvPolynomial.algebraMap_eq]
  exact (sp_comp _ _).trans (congrArg sp (map_comp_C _ _))

theorem equation_chart (B : MarkedSystem j M) {u : Y ⟶ family B.I p}
    (hu : Cut u (first B.I p ≫ j) (second B.I p) B.form) :
    Equation u (D.paramChart hj B.I)
      (affineForm (D.eval B.fixed) (fun i => D.eval (B.terms i))) := by
  rw [← B.form_eval D.r D.v]
  refine hu _ _ _ (C.comp D.r) _ D.i (by simp [D.hi]) (D.param_snd hj _) ?_
  rw [← Category.assoc,D.param_fst,Category.assoc,D.coord,sp,affinePoint_natural]

end Coordinates

namespace MarkedSystem
variable (B : MarkedSystem j M) (hj : j ≫ projectiveStructure k n = p)
    [hp : SmoothOfRelativeDimension (m+1) p]

include hj hp in
theorem moving_coordinate (x : X) :
    ∃ D : Coordinates j x, ∀ z : Spec (.of (MvPolynomial B.I D.A)),
      sp C z = D.z → Transverse (C.comp D.r)
        (affineForm (D.eval B.fixed) (fun i => D.eval (B.terms i))) z := by
  by_cases hx : x ∈ M
  · obtain ⟨D,_,hD⟩ := B.marked x hx
    refine ⟨D,fun z hz => affine_transverse_fixed _ _ _ _ ?_ ?_⟩
    · rwa [hz]
    · rw [hz]
      exact fun i => B.double i x hx D
  obtain ⟨D,_⟩ := Coordinates.exists_standard (m := m+1) j hj x
  obtain ⟨i,hi⟩ := B.away x hx
  refine ⟨D,fun z hz => affine_transverse _ _ _ _ i ?_⟩
  have H := mt (D.mem (B.hom_terms i) B.hd).mpr hi
  rw [← hz] at H
  exact H

include hj hp in
theorem total_dimension {u : Y ⟶ family B.I p} [IsClosedImmersion u]
    (hu : Cut u (first B.I p ≫ j) (second B.I p) B.form) :
    SmoothOfRelativeDimension (m + Fintype.card B.I)
      (u ≫ second B.I p ≫ ground B.I k) := by
  haveI := polynomial_dimension k B.I
  haveI := dimension_on_pullback (IsPullback.of_hasPullback p (ground B.I k)) hp
  haveI H : SmoothOfRelativeDimension (m + Fintype.card B.I + 1)
      (second B.I p ≫ ground B.I k) := by
    rw [show m + Fintype.card B.I + 1 = m+1 + Fintype.card B.I by omega]
    exact smoothOfRelativeDimension_comp _ _ _ _
  rw [dimAt_iff]
  intro y
  obtain ⟨D,hD⟩ := B.moving_coordinate (m := m) hj (first B.I p (u y))
  obtain ⟨z,hz,hy⟩ := Scheme.exists_preimage_of_isPullback (D.param_square hj B.I)
    D.z (u y) D.at_point
  exact equation_dimAt (D.param_base hj _) (D.equation_chart hj B hu) (hD z hz) hy.symm

include hj hp in
theorem general_smooth [CharZero k] [IsProper p] {u : Y ⟶ family B.I p}
    [IsClosedImmersion u] (hu : Cut u (first B.I p ≫ j) (second B.I p) B.form) :
    ∃ a : B.I → k, ∀ {V : Scheme.{0}} {v : V ⟶ Y} {q : V ⟶ Spec (.of k)},
      IsPullback v q (u ≫ second B.I p) (sp (MvPolynomial.eval a)) → Smooth q := by
  haveI := B.total_dimension (m := m) hj hu
  haveI H := SmoothOfRelativeDimension.smooth (m + Fintype.card B.I)
    (u ≫ second B.I p ≫ ground B.I k)
  rw [← Category.assoc] at H
  haveI := polynomial_dimension k B.I
  haveI := SmoothOfRelativeDimension.smooth (Fintype.card B.I) (ground B.I k)
  haveI := SmoothOfRelativeDimension.smooth (m+1) p
  obtain ⟨F,ne,h⟩ := GenericSmoothness.principal_smooth_parameters
    (u ≫ second B.I p) (ground B.I k)
  obtain ⟨a,ha⟩ : ∃ a, MvPolynomial.eval a F ≠ 0 := by
    by_contra! h
    exact ne (MvPolynomial.funext fun v => by rw [h,map_zero])
  refine ⟨a,?_⟩
  intro V v q sq
  apply h _ sq
  intro x
  rw [Subsingleton.elim x (IsLocalRing.closedPoint k)]
  exact mt (closed_preimage (MvPolynomial.eval a) F).mp ha

end MarkedSystem

end
end ConjectureE.Hypersurface
