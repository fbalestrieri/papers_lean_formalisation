import ConjectureE.ComparisonTheory.GoodChart

/-! # The dimension drop on an affine chart -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.ComparisonTheory.Curves
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}}
    {A R C : Type} [CommRing A] [CommRing R] [CommRing C] {k : Type} [Field k]
open TopologicalSpace

open Spread
variable {Ω : Type} [Field Ω] {E P M N H F G : Scheme.{0}}
open SmoothDimension
attribute [local instance] Polynomial.algebra
variable {m : ℕ}

theorem affine_coordinate {c : k →+* A} (hc : c.IsStandardSmoothOfRelativeDimension (m+1)) :
    let R := MvPolynomial (Fin m) k
    ∃ t : space A ⟶ space (Polynomial R), Etale t ∧
      t ≫ spec (algebraMap R (Polynomial R)) ≫ spec (algebraMap k R) = spec c := by
  let R := MvPolynomial (Fin m) k
  let E := (MvPolynomial.finSuccEquiv k m).symm
  obtain ⟨g,eg,hg⟩ := hc.exists_etale_mvPolynomial
  let f := g.comp E.toRingHom
  have hf : f.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective E.bijective) hg
  refine ⟨spec f,HasRingHomProperty.Spec_iff.mpr hf,?_⟩
  rw [spec_comp,← IsScalarTower.algebraMap_eq,spec_comp]
  have e : f.comp (algebraMap k (Polynomial R)) = c := by
    rw [← eg]
    exact RingHom.ext fun x => congrArg g (E.commutes x)
  rw [e]

structure Drop (p : X ⟶ space k) (m : ℕ) where
  B : Scheme.{0}
  [aff : IsAffine B]
  [integral : IsIntegral B]
  q : B ⟶ space k
  [dim : SmoothOfRelativeDimension m q]
  Y : Scheme.{0}
  [affine : IsAffine Y]
  [inhabited : Nonempty Y]
  i : Y ⟶ X
  [openTotal : IsOpenImmersion i]
  f : Y ⟶ B
  eq : i ≫ p = f ≫ q
  chart : OpenLine q f

attribute [instance] Drop.aff Drop.integral Drop.dim Drop.affine Drop.inhabited Drop.openTotal

theorem drop_dimension [CharZero k] [Nonempty X] (p : X ⟶ space k)
    [SmoothOfRelativeDimension (m+1) p] : Nonempty (Drop p m) := by
  obtain ⟨A,i,c,hi,⟨x,-⟩,he,hc⟩ := standard_chart (n := m+1) p (Classical.arbitrary X)
  let R := MvPolynomial (Fin m) k
  let q := spec (algebraMap k R)
  haveI : IsIntegral (space R) := (affine_isIntegral_iff _).mpr inferInstance
  haveI : SmoothOfRelativeDimension m q := by
    simpa only [Fintype.card_fin] using Hypersurface.polynomial_dimension k (Fin m)
  haveI : Nonempty ↥(space A) := ⟨x⟩
  obtain ⟨t,ht,ht'⟩ := affine_coordinate hc
  obtain ⟨C⟩ := ring_chart q t
  refine ⟨{ B := C.T, integral := isIntegral_of_isOpenImmersion C.i, q := C.i ≫ q,
            dim := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension m)
              inferInstance C.i, Y := C.Y, i := C.l ≫ i, f := C.g, eq := ?_, chart := C.curve }⟩
  rw [Category.assoc,show i ≫ p = spec c from he,← ht',← Category.assoc C.g,C.eq.symm]
  simp only [q,Category.assoc]
  rfl

end
end ConjectureE.ComparisonTheory.Curves
