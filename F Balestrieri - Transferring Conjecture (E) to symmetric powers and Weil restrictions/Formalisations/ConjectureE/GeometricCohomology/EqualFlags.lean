import ConjectureE.GeometricCohomology.FixedDegree

/-! # Smooth complete-intersection flags of equal degree -/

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

variable {D D' Z : Scheme.{0}} {r : ℕ} {u : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}

/-- The order on the equations is reversed so that the last new
equation can be consed to an already constructed list. -/
inductive Flag (j : X ⟶ Proj G) (p : X ⟶ Spec (.of k)) (d : ℕ) :
    ∀ {D : Scheme.{0}} {r : ℕ}, ℕ → (D ⟶ X) → (Fin r → Poly k) → Prop
  | start (m : ℕ) (sm : SmoothOfRelativeDimension m p) (gi : GeometricallyIntegral p) :
      Flag j p d m (𝟙 X) (r := 0) Fin.elim0
  | step {D D' : Scheme.{0}} {r m : ℕ} {u : D ⟶ X} {F : Fin r → Poly k}
      (previous : Flag j p d (m+1) u F) {l : D' ⟶ D} (cl : IsClosedImmersion l)
      {f : Poly k} (hom : f.IsHomogeneous d) (cut : Cut l (u ≫ j) (u ≫ p) f)
      (sm : SmoothOfRelativeDimension m (l ≫ u ≫ p)) (gi : GeometricallyIntegral (l ≫ u ≫ p)) :
      Flag j p d m (l ≫ u) (Fin.cons f F)

namespace Flag

theorem closed (H : Flag j p d m u F) : IsClosedImmersion u := by
  induction H with
  | start => infer_instance
  | step _ cl _ _ _ _ ih => infer_instance

theorem smooth (H : Flag j p d m u F) : SmoothOfRelativeDimension m (u ≫ p) := by
  cases H with
  | start _ sm _ => rwa [Category.id_comp]
  | step _ _ _ _ sm _ => rwa [Category.assoc]

theorem integral (H : Flag j p d m u F) : GeometricallyIntegral (u ≫ p) := by
  cases H with
  | start _ _ gi => rwa [Category.id_comp]
  | step _ _ _ _ _ gi => rwa [Category.assoc]

theorem homogeneous (H : Flag j p d m u F) (i : Fin r) : (F i).IsHomogeneous d := by
  induction H with
  | start => exact Fin.elim0 i
  | step _ _ hom _ _ _ ih => exact Fin.cases hom ih i

theorem exists_flag [CharZero k] [IsClosedImmersion j]
    [IsProper p] [GeometricallyIntegral p] (hj : j ≫ projectiveStructure k n = p)
    (r m : ℕ) (hm : 1 ≤ m) (hd : 0 < d) [SmoothOfRelativeDimension (m+r) p] :
    ∃ (D : Scheme.{0}) (u : D ⟶ X) (F : Fin r → Poly k), Flag j p d m u F := by
  induction r generalizing m with
  | zero => exact ⟨_,_,_,.start m inferInstance inferInstance⟩
  | succ r ih =>
    haveI : SmoothOfRelativeDimension (m+1+r) p := by
      rw [show m+1+r = m+r.succ by omega]
      infer_instance
    obtain ⟨D,u,F,H⟩ := ih (m+1) (by omega)
    haveI := H.closed
    haveI := H.smooth
    haveI := H.integral
    have hu : (u ≫ j) ≫ projectiveStructure k n = u ≫ p := by rw [Category.assoc,hj]
    obtain ⟨f,D',l,hf,hl,cut,sm,gi⟩ := bertini_degree hu hm hd
    exact ⟨_,_,_,H.step hl hf cut sm gi⟩

end Flag

/-- Simultaneous vanishing as a scheme-theoretic condition, tested on
arbitrary affine schemes where a projective coordinate equals one. -/
def ZeroScheme (u : D ⟶ X) (j : X ⟶ Proj G)
    (q : X ⟶ Spec (.of R)) (P : Fin r → Poly R) : Prop :=
  ∀ (A : Type) [CommRing A] (x : Spec (.of A) ⟶ X) (b : R →+* A) (c : k →+* A)
    (v : Fin (n+1) → A) (i : Fin (n+1)) (h : v i = 1),
    x ≫ q = sp b → x ≫ j = affinePoint c v i h →
      (Factors u x ↔ ∀ l, eval₂Hom b v (P l) = 0)

namespace ZeroScheme

variable {q : X ⟶ Spec (.of R)} {P : Fin r → MvPolynomial (Fin (n+1)) R}

theorem start (j : X ⟶ Proj G) (q : X ⟶ Spec (.of R)) :
    ZeroScheme (𝟙 X) j q (r := 0) Fin.elim0 := by
  intro A _ x b c v i h hx he
  exact ⟨fun _ i => Fin.elim0 i,fun _ => ⟨x,Category.comp_id _⟩⟩

theorem step (H : ZeroScheme u j q P) {l : D' ⟶ D} {f : Poly R}
    (cut : Cut l (u ≫ j) (u ≫ q) f) :
    ZeroScheme (l ≫ u) j q (Fin.cons f P) := by
  intro A _ x b c v i h hx he
  have eq (y : Spec (.of A) ⟶ D) (hy : y ≫ u = x) :=
    (cut A y b c v i h (by rw [← Category.assoc,hy,hx]) (by rw [← Category.assoc,hy,he])).factors
  constructor
  · rintro ⟨a,rfl⟩
    have ha := Category.assoc a l u
    have H' := (H A _ b c v i h hx he).mp ⟨a ≫ l,ha⟩
    exact Fin.cases ((eq (a ≫ l) ha).mp ⟨a,rfl⟩) H'
  · intro hm
    obtain ⟨y,hy⟩ := (H A _ b c v i h hx he).mpr fun t => hm t.succ
    obtain ⟨a,ha⟩ := (eq y hy).mpr (hm 0)
    exact ⟨a,by rw [← Category.assoc,ha,hy]⟩

end ZeroScheme

theorem Flag.zero (H : Flag j p d m u F) : ZeroScheme u j p F := by
  induction H with
  | start => exact .start _ _
  | step _ _ _ cut _ _ ih => exact ih.step cut

end
end ConjectureE.GeometricCohomology
