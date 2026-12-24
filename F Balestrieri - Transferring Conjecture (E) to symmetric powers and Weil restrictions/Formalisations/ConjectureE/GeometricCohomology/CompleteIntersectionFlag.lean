import ConjectureE.GeometricCohomology.ExtendFlag
import ConjectureE.GeometricCohomology.SmoothMember

/-! # Smooth flags for complete intersections of equal degree -/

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

variable {i : D ⟶ X}

namespace ZeroScheme

variable [CharZero k] [IsClosedImmersion j] [IsClosedImmersion i]
    [IsProper p] [GeometricallyIntegral p]
    [hp : SmoothOfRelativeDimension (m+r) p] [hi : SmoothOfRelativeDimension m (i ≫ p)]

theorem factor_flag (H : ZeroScheme i j p F)
    (hj : j ≫ projectiveStructure k n = p) (hF : ∀ l, (F l).IsHomogeneous d)
    (hd : 0 < d) (hm : 1 ≤ m) :
    ∃ (Y : Scheme.{0}) (a : Y ⟶ X) (F' : Fin r → Poly k) (e : D ⟶ Y),
      IsIso e ∧ e ≫ a = i ∧ Flag j p d m a F' := by
  induction r generalizing X with
  | zero =>
    rw [Subsingleton.elim F Fin.elim0] at H
    exact ⟨_,_,_,i,H.isIso,Category.comp_id _,Flag.start m hp inferInstance⟩
  | succ r ih =>
    let P (a : Fin r) := F a.succ
    have e : F = Fin.cons (F 0) P := funext (Fin.cases rfl fun _ => rfl)
    rw [e] at H
    have hP (a) : (P a).IsHomogeneous d := hF a.succ
    obtain ⟨f,Y,a,hf,ha,hc,hs,gi,b,hb,hb'⟩ :=
      H.smooth_member (m := m) hj (hF 0) hP hd hm
    haveI : IsClosedImmersion (b ≫ a) := hb.symm ▸ inferInstanceAs (IsClosedImmersion i)
    haveI := IsClosedImmersion.of_comp b a
    haveI : SmoothOfRelativeDimension m (b ≫ a ≫ p) := by
      rw [← Category.assoc,hb]
      exact hi
    have hj' : (a ≫ j) ≫ projectiveStructure k n = a ≫ p := by rw [Category.assoc,hj]
    obtain ⟨V,l,Q,w,hw,he,hQ⟩ := ih hb' hj' hP
    obtain ⟨P',hP'⟩ := hQ.extend hc hf
    exact ⟨V,_,P',w,hw,by rw [← Category.assoc,he,hb],hP'⟩

/-- Smoothness and the expected dimension of the common zero locus
suffice for a smooth flag ending in that very subscheme. The original
intermediate intersections need not be smooth. -/
theorem flag (H : ZeroScheme i j p F)
    (hj : j ≫ projectiveStructure k n = p) (hF : ∀ l, (F l).IsHomogeneous d)
    (hd : 0 < d) (hm : 1 ≤ m) (hr : 0 < r) :
    ∃ F' : Fin r → Poly k, Flag j p d m i F' := by
  obtain ⟨Y,a,F',e,he,h,h'⟩ := H.factor_flag hj hF hd hm
  exact ⟨F',h ▸ h'.precompose hr e⟩

end ZeroScheme

end
end ConjectureE.GeometricCohomology
