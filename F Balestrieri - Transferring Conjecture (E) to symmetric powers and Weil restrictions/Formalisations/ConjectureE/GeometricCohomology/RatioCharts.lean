import ConjectureE.GeometricCohomology.OpenGraph

/-! # Complete-intersection equations in every parameter chart -/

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
local notation "G" => projGrading k n
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {i : D ⟶ X}

theorem zeros_exist (j : X ⟶ Proj G) (q : X ⟶ Spec (.of R)) [IsAffineHom j]
    {P : Fin r → MvPolynomial (Fin (n+1)) R} (hP : ∀ i, (P i).IsHomogeneous d) :
    ∃ (Y : Scheme.{0}) (a : Y ⟶ X), IsClosedImmersion a ∧ ZeroScheme a j q P := by
  induction r with
  | zero =>
    rw [Subsingleton.elim P Fin.elim0]
    exact ⟨_,_,inferInstance,.start _ _⟩
  | succ r ih =>
    let Q := fun i : Fin r => P i.succ
    obtain ⟨Y,a,ha,H⟩ := ih (P := Q) (fun i => hP i.succ)
    obtain ⟨Z,b,hb,hc⟩ := exists_cut (a ≫ j) (a ≫ q) (hP 0)
    rw [show P = Fin.cons (P 0) Q from funext (Fin.cases rfl fun _ => rfl)]
    exact ⟨_,b ≫ a,inferInstance,H.step hc⟩

variable {Q : Fin (r+1) → MvPolynomial (Fin (n+1)) k}

abbrev numerators (Q : Fin (r+1) → Poly k) (l : Fin (r+1)) : Fin r → Poly k :=
  Q ∘ l.succAbove

theorem ZeroScheme.reorder (H : ZeroScheme i j p Q) (l : Fin (r+1)) :
    ZeroScheme i j p (Fin.cons (Q l) (numerators Q l)) := by
  intro A _ x a c v s hs hx hc
  rw [H A _ _ _ _ s hs hx hc,Fin.forall_iff_succAbove l,Fin.forall_fin_succ]
  rfl

/-- The equations on the parameter chart where the l-th homogeneous
parameter is invertible. No smooth flag is specified. -/
structure RatioChart (j : X ⟶ Proj G) (p : X ⟶ Spec (.of k))
    (Q : Fin (r+1) → Poly k) (l : Fin (r+1)) where
  Z : Scheme.{0}
  u : Z ⟶ family (Fin r) p
  [closed : IsClosedImmersion u]
  equations : Ratios u j (Q l) (numerators Q l)

attribute [instance] RatioChart.closed

theorem RatioChart.exists_chart [IsAffineHom j] (p : X ⟶ Spec (.of k))
    (hQ : ∀ l, (Q l).IsHomogeneous d) (l : Fin (r+1)) :
    Nonempty (RatioChart j p Q l) := by
  haveI : IsAffineHom (first (Fin r) p) :=
    MorphismProperty.pullback_fst p (ground (Fin r) k) inferInstance
  obtain ⟨Z,u,hu,H⟩ := zeros_exist (first (Fin r) p ≫ j) (second _ p)
    (P := ratioTuple (Q l) (numerators Q l))
    (fun s => ratio_hom (hQ (l.succAbove s)) (hQ l) s)
  exact ⟨⟨Z,u,H⟩⟩

end
end ConjectureE.GeometricCohomology
