import ConjectureE.GeometricCohomology.AffineDimension

/-! # Every component has at least the expected dimension -/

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

variable {r : ℕ} {u : Y ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}

theorem ZeroScheme.dimension_lower [Infinite k] [IsIntegral X] [IsClosedImmersion u]
    [hp : SmoothOfRelativeDimension (m+r) p] (H : ZeroScheme u j p F)
    {U S : Set Y} (hU : IsOpen U) (hne : U.Nonempty) (hS : U ⊆ S) :
    ↑m ≤ topologicalKrullDim S := by
  obtain ⟨O,hO,rfl⟩ := u.isClosedEmbedding.isInducing.isOpen_iff.mp hU
  obtain ⟨y,hy⟩ := hne
  let V : X.Opens := ⟨O,hO⟩
  let t : V := ⟨u y,hy⟩
  obtain ⟨C,hC⟩ := coordinate_cover (V.ι ≫ j)
  obtain ⟨l,x,hx⟩ := C.openCover.exists_eq t
  obtain ⟨c,v,b,h,hc⟩ := hC l
  let a := C.f l ≫ V.ι
  obtain ⟨z,hz⟩ := sp_surjective (a ≫ p)
  rw [← Category.assoc] at hc
  obtain ⟨w,sq⟩ := H.quotient_square hz.symm hc
  haveI : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (C.f l ≫ V.ι))
  haveI : IsOpenImmersion w := MorphismProperty.of_isPullback sq.flip
    (inferInstanceAs (IsOpenImmersion a))
  have he : u y = a x := congrArg V.ι hx.symm
  obtain ⟨s,_,_⟩ := Scheme.exists_preimage_of_isPullback sq y x he
  let f := fun i => eval₂Hom z v (F i)
  haveI : Nonempty (Spec (.of (eqQuotient f))) := ⟨s⟩
  haveI : Nonempty (Spec (C.X l)) := ⟨x⟩
  haveI : IsDomain (C.X l) :=
    (affine_isIntegral_iff (C.X l)).mp (isIntegral_of_isOpenImmersion a)
  haveI := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (m+r)) hp a
  have hw (z : Spec (.of (eqQuotient f))) : w z ∈ S := by
    apply hS
    change u (w z) ∈ O
    rw [← Scheme.Hom.comp_apply,sq.w]
    exact (C.f l (equationsIn f z)).property
  exact (affine_lower (m := m) (a ≫ p) f).trans
    (IsInducing.topologicalKrullDim_le (w.isOpenEmbedding.isInducing.codRestrict hw))

theorem ZeroScheme.component_lower [Infinite k] [IsIntegral X] [IsClosedImmersion u]
    [SmoothOfRelativeDimension (m+r) p] [TopologicalSpace.NoetherianSpace Y]
    (H : ZeroScheme u j p F) (T : irreducibleComponents Y) :
    ↑m ≤ topologicalKrullDim T.val := by
  obtain ⟨O,hO,hne,hT⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ T.property
  exact H.dimension_lower hO hne hT

end
end ConjectureE.GeometricCohomology
