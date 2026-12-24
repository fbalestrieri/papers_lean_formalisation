import ConjectureE.GeometricCohomology.ExceptionalProduct

/-! # The blow-down as a closed immersion on every parameter fibre -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
     {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {i : D ⟶ X} {Q : Fin (r+1) → MvPolynomial (Fin (n+1)) k}

namespace ProjectiveGraph
variable (A : ProjectiveGraph j p Q)

variable {c : T ⟶ Spec (.of k)} {t : T ⟶ Proj (projGrading k r)}
    {w : Y ⟶ A.Z} {q : Y ⟶ T}

def baseGraph (p : X ⟶ Spec (.of k)) (ht : t ≫ projectiveStructure k r = c) :
    pullback p c ⟶ parameterProduct p r :=
  pullback.lift (pullback.fst p c) (pullback.snd p c ≫ t)
    (by rw [Category.assoc,ht,pullback.condition])

theorem baseGraph_square (p : X ⟶ Spec (.of k)) (ht : t ≫ projectiveStructure k r = c) :
    IsPullback (baseGraph p ht) (pullback.snd p c) (parameterMap p r) t := by
  apply IsPullback.of_right _ (show baseGraph p ht ≫ parameterMap p r = _ from pullback.lift_snd ..)
    (IsPullback.of_hasPullback p _)
  rw [baseGraph,pullback.lift_fst,ht]
  exact .of_hasPullback ..

def fibreIn (sq : IsPullback w q A.f t) (ht : t ≫ projectiveStructure k r = c) :
    Y ⟶ pullback p c :=
  pullback.lift (w ≫ A.β) q (by
    rw [Category.assoc,A.over_ground,← Category.assoc,sq.w,Category.assoc,ht])

theorem fibreIn_square (sq : IsPullback w q A.f t) (ht : t ≫ projectiveStructure k r = c) :
    IsPullback w (A.fibreIn sq ht) A.u (baseGraph p ht) := by
  apply IsPullback.of_bot _ _ (baseGraph_square p ht)
  · rw [fibreIn,pullback.lift_snd]
    exact sq
  · apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,baseGraph,pullback.lift_fst,fibreIn,pullback.lift_fst]
    · rw [Category.assoc,Category.assoc,baseGraph,pullback.lift_snd,
        ← Category.assoc (A.fibreIn sq ht),fibreIn,pullback.lift_snd]
      exact sq.w

instance fibreIn_closed (sq : IsPullback w q A.f t) (ht : t ≫ projectiveStructure k r = c) :
    IsClosedImmersion (A.fibreIn sq ht) :=
  MorphismProperty.of_isPullback (A.fibreIn_square sq ht) A.closed

@[reassoc] theorem fibreIn_base (sq : IsPullback w q A.f t)
    (ht : t ≫ projectiveStructure k r = c) :
    A.fibreIn sq ht ≫ pullback.fst p c = w ≫ A.β := pullback.lift_fst ..

@[reassoc] theorem fibreIn_over (sq : IsPullback w q A.f t)
    (ht : t ≫ projectiveStructure k r = c) :
    A.fibreIn sq ht ≫ pullback.snd p c = q := pullback.lift_snd ..

theorem common_fibre [IsAffineHom j] (hi : ZeroScheme i j p Q)
    (hQ : ∀ l, (Q l).IsHomogeneous d)
    (sq : IsPullback w q A.f t) (ht : t ≫ projectiveStructure k r = c) :
    Factors (A.fibreIn sq ht) (overMap i p c) := by
  rw [factors_square (A.fibreIn_square sq ht)]
  have he : overMap i p c ≫ baseGraph p ht = baseGraph (i ≫ p) ht ≫ productMap i p r := by
    apply pullback.hom_ext
    · simp only [baseGraph,productMap,baseMap,overMap,Category.assoc,pullback.lift_fst,
        pullback.lift_fst_assoc]
    · simp only [baseGraph,productMap,parameterMap,overMap,Category.assoc,pullback.lift_snd,
        pullback.lift_snd_assoc]
  rw [he]
  exact (A.product_lift hi hQ).comp _

end ProjectiveGraph

end
end ConjectureE.GeometricCohomology
