import Transfer.SymmetricMapSupport

/-! # Marked geometric fibres exhaust the coordinates of a configuration -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer.SymmetricMap
open ZeroCycle SheafLift Symmetric.Atlas
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k L K F M : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Field K]
    [Field F] [Field M] [Algebra L K] [Module.Finite L K] [Algebra L F]
    {m : ℕ} {X Y S T : Scheme.{0}}

open AffineSymmetricPower
attribute [local instance] MarkedCycleFibre.algebra MarkedCycleFibre.finite MarkedCycleFibre.closed
variable {σ Ω : Type} [Field Ω] [Algebra k M] {p : X ⟶ space k} [IsProper p]
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    {l : Fin m}
local notation "ε" => (∅ : Set (Equiv.Perm (Fin m)))
local notation "P" => globalQuotient p (i := i) ε
local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "R" => unordered p (i := i) (Fin m)

omit [Algebra k M] in
theorem ordered_lift [IsAlgClosed Ω] (u : space M ⟶ (W).toScheme) (v : space Ω ⟶ space M) :
    ∃ z : space Ω ⟶ P, z ≫ R = v ≫ u ≫ (W).ι ∧
      Function.Injective (fun j => z ≫ entry p j) := by
  haveI : Surjective R := unordered_surjective p
  obtain ⟨z,hz⟩ := Gabber.Twist.Weight.Fibre.lift_geometric R (v ≫ u ≫ (W).ι)
    ((R).surjective _)
  refine ⟨z,hz,(ordered_hit p z (IsLocalRing.closedPoint Ω)).mp ?_⟩
  rw [hz]
  exact (u (v (IsLocalRing.closedPoint Ω))).property

omit [IsProper p] in
theorem swap (z : space Ω ⟶ P) (l t : Fin m) :
    ∃ y : space Ω ⟶ P, y ≫ R = z ≫ R ∧ y ≫ entry p l = z ≫ entry p t := by
  haveI : Nonempty (Fin m) := ⟨l⟩
  let D := ordered_product p (i := i) (ι := Fin m)
  let a := Equiv.swap l t
  let y := D.lift (z ≫ quotientStructure p (i := i) ε)
    (fun j => z ≫ entry p (i := i) (a j)) (fun j => by rw [Category.assoc,entry_over])
  have hy (j) : y ≫ entry p j = z ≫ entry p (a j) := D.lift_proj ..
  exact ⟨y,((ordered_fibre p _ _).mpr ⟨a,hy⟩).symm,by rw [hy,show a l = t from Equiv.swap_apply_left ..]⟩

omit [IsProper p] in
theorem marking {u : space M ⟶ (W).toScheme} {Z : Finset (ClosedPoint (extended M p))}
    (B : MarkedCycleFibre p (i := i) M m l u Z) (v : space Ω ⟶ space M)
    (z : space Ω ⟶ P) (hz : z ≫ R = v ≫ u ≫ (W).ι) (t : Fin m) :
    ∃ w : space Ω ⟶ Spec B.ring, w ≫ B.immersion ≫ structureMap M p = v ∧
      w ≫ B.immersion ≫ ZeroCycle.projection M p = z ≫ entry p t := by
  obtain ⟨y,hy,ht⟩ := swap z l t
  let b := y ≫ forgetGlobal p (i := i) (Set.empty_subset (stabilizer l))
  have hb : v ≫ u ≫ (W).ι = b ≫ ProjectiveQuotient.projection p l := by
    rw [← hz,← hy,show b = y ≫ forgetGlobal p (i := i) (Set.empty_subset (stabilizer l)) from rfl,Category.assoc,forget_comp]
  let w := pullback.lift _ _ hb
  refine ⟨w ≫ B.fibreIso.hom,?_,?_⟩
  · rw [Category.assoc,show B.immersion ≫ structureMap M p = _ from B.immersion_over,
      ← B.field_projection,Iso.hom_inv_id_assoc]
    exact pullback.lift_fst ..
  rw [Category.assoc,show B.immersion ≫ ZeroCycle.projection M p = _ from B.evaluation,
    Iso.hom_inv_id_assoc,← Category.assoc,show w ≫ pullback.snd _ _ = _ from pullback.lift_snd ..]
  exact (Category.assoc ..).trans ht

end
end ConjectureE.Transfer.SymmetricMap
