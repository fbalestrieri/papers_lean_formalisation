import ConjectureE.GeometricCohomology.ParameterCharts

/-! # The projective parameter product and its affine open cover -/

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
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

abbrev parameterProduct (p : X ⟶ Spec (.of k)) (r : ℕ) :=
  pullback p (projectiveStructure k r)

abbrev baseMap (p : X ⟶ Spec (.of k)) (r : ℕ) :=
  pullback.fst p (projectiveStructure k r)

abbrev parameterMap (p : X ⟶ Spec (.of k)) (r : ℕ) :=
  pullback.snd p (projectiveStructure k r)

variable (p) (l : Fin (r+1))

def chartIn : family (Fin r) p ⟶ parameterProduct p r :=
  pullback.lift (first (Fin r) p) (second _ p ≫ parameterChart k l)
    (by rw [Category.assoc,parameterChart_over]; exact pullback.condition)

@[reassoc] theorem chartIn_base : chartIn p l ≫ baseMap p r = first (Fin r) p :=
  pullback.lift_fst ..

@[reassoc] theorem chartIn_parameter :
    chartIn p l ≫ parameterMap p r = second _ p ≫ parameterChart k l :=
  pullback.lift_snd ..

theorem chartIn_square :
    IsPullback (chartIn p l) (second (Fin r) p) (parameterMap p r) (parameterChart k l) := by
  apply IsPullback.of_right _ (chartIn_parameter p l) (IsPullback.of_hasPullback p _)
  rw [chartIn_base,parameterChart_over]
  exact .of_hasPullback ..

instance chartIn_open : IsOpenImmersion (chartIn p l) :=
  MorphismProperty.of_isPullback (chartIn_square p l).flip
    (inferInstanceAs (IsOpenImmersion (parameterChart k l)))

theorem product_cover (z : parameterProduct p r) : ∃ l : Fin (r+1), z ∈ Set.range (chartIn p l) := by
  obtain ⟨l,x,hx⟩ := parameter_cover k (parameterMap p r z)
  obtain ⟨t,ht,_⟩ := Scheme.exists_preimage_of_isPullback (chartIn_square p l) z x hx.symm
  exact ⟨l,t,ht⟩

end
end ConjectureE.GeometricCohomology
