import ConjectureE.SheafLift.ProjectiveVectors

/-! # Transition functions on standard projective charts -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Projective
open ProjectiveSpace ConjectureEGeometry.AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

open Divisor

abbrev P (k : Type) [Field k] (d : ℕ) := Proj (projGrading k d)

abbrev chart (k : Type) [Field k] (d : ℕ) (i : Fin (d+1)) : (P k d).Etale :=
  MorphismProperty.Over.mk ⊤ (chartMap k i) (inferInstance : Etale (chartMap k i))

instance chart_open (i : Fin (d+1)) : IsOpenImmersion (chart k d i).hom :=
  inferInstanceAs (IsOpenImmersion (chartMap k i))

theorem chart_cover (k : Type) [Field k] (d : ℕ) :
    Covers (fun i => toTop (chart k d i)) := by
  intro t
  obtain ⟨i,u,hu⟩ := (standardCover k d).exists_eq t
  exact ⟨i,u,hu⟩

abbrev Tag (V : (P k d).Etale) := Tags (chart k d) V

variable {V W : (P k d).Etale}

abbrev arrow (a : Tag V) : V.left ⟶ space (chartRing k a.1) := a.2.left

theorem over_chart (a : Tag V) : arrow a ≫ chartMap k a.1 = V.hom :=
  MorphismProperty.Over.w _

theorem vector_mul (a b : Tag V) (j : Fin (d+1)) :
    vector (arrow a) b.1 * vector (arrow b) j = vector (arrow a) j :=
  vector_change _ _ ((over_chart a).trans (over_chart b).symm) j

def transUnit (a b : Tag V) : Γ(V.left,⊤)ˣ where
  val := vector (arrow a) b.1
  inv := vector (arrow b) a.1
  val_inv := (vector_mul a b a.1).trans (vector_self _)
  inv_val := (vector_mul b a b.1).trans (vector_self _)

theorem trans_mul (a b c : Tag V) :
    transUnit a b * transUnit b c = transUnit a c := Units.ext (vector_mul a b c.1)

theorem trans_res (l : W ⟶ V) (a b : Tag V) :
    transUnit (pullTag l a) (pullTag l b) = unitsOf l.left (transUnit a b) :=
  Units.ext (vector_comp l.left (arrow a) b.1)

theorem zero_on_chart [CharZero k] [IsAlgClosed k] (i : Fin (d+1)) (c : Pic.H (P k d)) :
    cohomologicalPullback (chart k d i).hom 1 c = 0 := by
  haveI := ProjectiveSpace.dehomogenize_iso i k
  have hv := (affine_vanish k (Other i)).of_retract (inv (spec (dehomogenize i k)))
    (spec (dehomogenize i k)) (IsIso.inv_hom_id _)
  exact hv.1 _

end
end ConjectureE.SheafLift.Projective
