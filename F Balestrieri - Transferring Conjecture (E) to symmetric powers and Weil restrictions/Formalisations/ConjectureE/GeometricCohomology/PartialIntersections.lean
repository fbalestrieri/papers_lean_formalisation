import ConjectureE.GeometricCohomology.IndependentEquations

/-! # Smoothness of partial intersections along the common zero scheme -/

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

namespace ZeroScheme

variable {D : Scheme.{0}} {r : ℕ} {u : D ⟶ X} {q : X ⟶ Spec (.of R)}
    {f g : MvPolynomial (Fin (n+1)) R} {F : Fin r → MvPolynomial (Fin (n+1)) R}

theorem swap (H : ZeroScheme u j q (Fin.cons f (Fin.cons g F))) :
    ZeroScheme u j q (Fin.cons g (Fin.cons f F)) := by
  intro A _ x b c v i h hx hc
  rw [H A _ _ _ _ _ h hx hc]
  constructor <;> intro H'
  · exact Fin.cases (H' 1) (Fin.cases (H' 0) fun t => H' t.succ.succ)
  · exact Fin.cases (H' 1) (Fin.cases (H' 0) fun t => H' t.succ.succ)

theorem isIso [Mono u] (H : ZeroScheme u j q (r := 0) Fin.elim0) : IsIso u := by
  have he : Factors u (𝟙 X) := by
    apply factors_coordinates j
    intro A _ x c v i hi hx
    obtain ⟨b,hb⟩ := sp_surjective ((x ≫ 𝟙 X) ≫ q)
    exact (H A _ b c v i hi hb.symm (by rw [Category.assoc]; exact hx)).mpr fun t => Fin.elim0 t
  obtain ⟨w,hw⟩ := he
  exact ⟨w,by rw [← cancel_mono u,Category.assoc,hw,Category.comp_id,Category.id_comp],hw⟩

theorem residual (H : ZeroScheme u j q (Fin.cons f F))
    {l : Y ⟶ X} [Mono l] (hl : Cut l j q f) :
    ∃ b : D ⟶ Y, b ≫ l = u ∧ ZeroScheme b (l ≫ j) (l ≫ q) F := by
  have h : Factors l u := by
    apply factors_coordinates j
    intro A _ x c v i hi hx
    obtain ⟨a,ha⟩ := sp_surjective ((x ≫ u) ≫ q)
    rw [← Category.assoc] at hx
    exact (hl A _ a c v i hi ha.symm hx).factors.mpr
      ((H A _ a c v i hi ha.symm hx).mp ⟨x,rfl⟩ 0)
  obtain ⟨b,hb⟩ := h
  refine ⟨b,hb,?_⟩
  intro A _ x a c v i hi hx hc
  rw [← Category.assoc] at hx hc
  have he := H A _ a c v i hi hx hc
  constructor
  · rintro ⟨z,rfl⟩ i
    exact he.mp ⟨z,by rw [Category.assoc,hb]⟩ i.succ
  · intro hm
    obtain ⟨z,hz⟩ := he.mpr (Fin.cases ((hl A _ a c v i hi hx hc).factors.mp ⟨x,rfl⟩) hm)
    exact ⟨z,by rw [← cancel_mono l,Category.assoc,hb,hz]⟩

/-- If the complete intersection obtained by one final cut is
smooth of the expected relative dimension, the preceding intersection
is smooth along it, without any smoothness assumption elsewhere. -/
theorem along [Mono u] [IsAffineHom j] [hu : SmoothOfRelativeDimension m (u ≫ q)]
    (H : ZeroScheme u j q (Fin.cons g F)) {v : Y ⟶ X} [Mono v]
    (H' : ZeroScheme v j q F) (hF : ∀ i, (F i).IsHomogeneous d)
    {z : D} {y : Y} (hy : v y = u z) (h0 : DimAt (m+r+1) q (u z)) :
    DimAt (m+1) (v ≫ q) y := by
  induction r generalizing X with
  | zero =>
    rw [Subsingleton.elim F Fin.elim0] at H'
    haveI := H'.isIso
    have sq : IsPullback v (v ≫ q) q (𝟙 _) := .of_horiz_isIso ⟨by rw [Category.comp_id]⟩
    exact DimAt.pull sq (hy.symm ▸ h0)
  | succ r ih =>
    let Q := fun i : Fin r => F i.succ
    have h : F = Fin.cons (F 0) Q := funext (Fin.cases rfl fun _ => rfl)
    rw [h] at H H'
    obtain ⟨Z,l,hl,hcut⟩ := exists_cut j q (hF 0)
    obtain ⟨b,hb,hb'⟩ := H.swap.residual hcut
    obtain ⟨a,ha,ha'⟩ := H'.residual hcut
    haveI := mono_of_mono_fac hb
    haveI := mono_of_mono_fac ha
    haveI : SmoothOfRelativeDimension m (b ≫ l ≫ q) := by
      rw [← Category.assoc,hb]
      exact hu
    have hzy : a y = b z := by
      apply l.isClosedEmbedding.injective
      change (a ≫ l) y = (b ≫ l) z
      rw [ha,hb,hy]
    rw [← ha,Category.assoc]
    refine ih hb' ha' (fun i => hF i.succ) hzy ?_
    have he : l (b z) = u z := congrArg (fun w : D ⟶ X => w z) hb
    exact H.swap.first_dim hcut he h0

end ZeroScheme

end
end ConjectureE.GeometricCohomology
