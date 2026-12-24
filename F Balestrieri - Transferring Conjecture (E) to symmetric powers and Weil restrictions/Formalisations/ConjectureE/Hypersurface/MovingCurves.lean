import ConjectureE.Hypersurface.MovingCut

/-! # Complete intersection curves with a prescribed moving family -/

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

open ZeroCycle
open RationalPoint (centre)
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {K : Type} [Field K] {D : Scheme.{0}} {i : D ⟶ X}
    {b : Spec (.of K) ⟶ X} {o : RationalPoint p}

/-- First choose the complete intersection through the marks. Its
deformation can be chosen afterwards for every fixed point on it. -/
theorem complete_intersection [CharZero k] [IsClosedImmersion j]
    [IsProper p] [GeometricallyIntegral p]
    (hj : j ≫ projectiveStructure k n = p) (hM : M.Finite)
    (hc : ∀ x ∈ M, IsClosed {x}) (hne : M.Nonempty) (r m : ℕ) (hm : 1 ≤ m)
    [SmoothOfRelativeDimension (m+r) p] :
    ∃ (D : Scheme.{0}) (i : D ⟶ X), IsClosedImmersion i ∧ M ⊆ Set.range i ∧
      SmoothOfRelativeDimension m (i ≫ p) ∧ GeometricallyIntegral (i ≫ p) ∧
      ∀ (o : RationalPoint p) (K : Type) [Field K] (b : Spec (.of K) ⟶ X),
        centre o ∈ Set.range i → b (IsLocalRing.closedPoint K) ∈ M →
        b (IsLocalRing.closedPoint K) ≠ centre o → Nonempty (Moving j o b i m) := by
  induction r generalizing m with
  | zero =>
    refine ⟨X,𝟙 _,inferInstance,fun x _ => ⟨x,rfl⟩,?_,?_,?_⟩
    · rw [Category.id_comp]
      exact ‹SmoothOfRelativeDimension (m+0) p›
    · rw [Category.id_comp]
      infer_instance
    · exact fun o K _ b _ _ h => Moving.initial (m := m) hj h
  | succ r ih =>
    haveI : SmoothOfRelativeDimension (m+1+r) p := by
      rw [show m+1+r = m+r.succ by omega]
      infer_instance
    obtain ⟨D,i,hi,sub,sm,ig,mov⟩ := ih (m+1) (by omega)
    have inj := i.isClosedEmbedding.injective
    have hc' : ∀ y ∈ i ⁻¹' M, IsClosed {y} := by
      intro y hy
      have he : i ⁻¹' {i y} = {y} := Set.ext fun _ => inj.eq_iff
      rw [← he]
      exact (hc (i y) hy).preimage i.continuous
    have hn' : (i ⁻¹' M).Nonempty := by
      obtain ⟨x,hx⟩ := hne
      obtain ⟨y,rfl⟩ := sub hx
      exact ⟨y,hx⟩
    have hj' : (i ≫ j) ≫ projectiveStructure k n = i ≫ p := by rw [Category.assoc,hj]
    obtain ⟨d,F,D',l,_,hd,hF,il,hl,sub',sm',ig'⟩ :=
      bertini hj' hm (hM.preimage inj.injOn) hc' hn' 0
    have marks : M ⊆ Set.range (l ≫ i) := by
      intro x hx
      obtain ⟨y,rfl⟩ := sub hx
      obtain ⟨z,rfl⟩ := sub' (show y ∈ i ⁻¹' M from hx)
      exact ⟨z,rfl⟩
    refine ⟨D',l ≫ i,inferInstance,marks,by rwa [Category.assoc],by rwa [Category.assoc],?_⟩
    intro o K _ b ho hb h
    obtain ⟨H⟩ := mov o K b (by obtain ⟨u,hu⟩ := ho; exact ⟨l u,hu⟩) hb h
    exact H.descend hj hm hF hd hl ho (marks hb)

end
end ConjectureE.Hypersurface
