import ConjectureE.GeometricCohomology.Restriction.GenericValues

/-! # Turning a rational function root into a homogeneous formula -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

open Cartan CategoryTheory.Limits ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
  {i : Y ⟶ X} {F : MvPolynomial (Fin (n+1)) ℂ} {ι : Type}

local notation "Idx" => Fin (n+1)
local notation "Poly" => MvPolynomial Idx ℂ
variable (hj : j ≫ projectiveStructure ℂ n = p) {l t : Fin (n+1)} {k : ℕ}

open Adjunction
open MvPolynomial hiding support
variable {hj} {x : Pt p}
  {e : ℕ} {L : Line (arcs p) ι}

theorem pivot_power {z : X} (s : Coords j z l) (d : ℕ) :
    ∃ P : Poly, P.IsHomogeneous d ∧ s.ev P = 1 := by
  refine ⟨MvPolynomial.X l ^ d,by simpa using (isHomogeneous_X ℂ l).pow d,?_⟩
  simp [Coords.ev,s.pivot]

theorem homogeneous_at {z : X} (s : Coords j z l) (F : Poly) :
    ∃ (d : ℕ) (P : Poly), P.IsHomogeneous d ∧ s.ev P = s.ev F := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨0,_,isHomogeneous_C _ _,rfl⟩
  | add F G h k =>
    obtain ⟨d,P,hP,h⟩ := h
    obtain ⟨m,Q,hQ,k⟩ := k
    obtain ⟨R,hR,r⟩ := pivot_power s m
    obtain ⟨S,hS,t⟩ := pivot_power s d
    refine ⟨d+m,P*R+S*Q,(hP.mul hR).add (hS.mul hQ),?_⟩
    rw [map_add,map_mul,map_mul,h,k,r,t,one_mul,mul_one,map_add]
  | mul_X F b h =>
    obtain ⟨d,P,hP,h⟩ := h
    refine ⟨d+1,P*MvPolynomial.X b,hP.mul (isHomogeneous_X _ _),?_⟩
    rw [map_mul,map_mul,h]

variable [AlgebraicGeometry.IsIntegral X]
local notation "η" => genericPoint X

theorem generic_fraction (s : Coords j η l) (k : ℕ) (f : X.functionFieldˣ) :
    ∃ (d : ℕ) (A B : Poly), A.IsHomogeneous (d + k) ∧ B.IsHomogeneous d ∧
      s.ev A ≠ 0 ∧ s.ev A = f.val * s.ev B := by
  obtain ⟨U,V,hV,h⟩ := s.fractions f.val
  obtain ⟨a,P,hP,hp⟩ := homogeneous_at s U
  obtain ⟨b,Q,hQ,hq⟩ := homogeneous_at s V
  obtain ⟨R,hR,hr⟩ := pivot_power s (b+k)
  obtain ⟨S,hS,hs⟩ := pivot_power s a
  refine ⟨a+b,P*R,S*Q,by rw [Nat.add_assoc]; exact hP.mul hR,hS.mul hQ,?_,?_⟩
  · rw [map_mul,hr,mul_one,hp]
    exact (show s.ev U = _ from h).symm ▸ (f.isUnit.mul hV).ne_zero
  rw [map_mul,map_mul,hr,hs,mul_one,one_mul,hp,hq]
  exact h

end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
