import Transfer.SymmetricMapGraph

/-! # Recovering the geometric points from a cycle equality -/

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

open PrincipalDegree
open FreeAbelianGroup (coeff)
attribute [local instance] Ideal.Quotient.field

variable {A : Type} [CommRing A]

theorem length_pos [IsArtinianRing A] (r : MaximalSpectrum A) :
    0 < PrincipalDegree.multiplicity r := by
  apply Nat.pos_of_ne_zero
  rw [PrincipalDegree.multiplicity,ne_eq,ENat.toNat_eq_zero]
  exact not_or.mpr ⟨Module.length_pos.ne',Module.length_ne_top⟩

/-- Every point of an embedded finite scheme has positive coefficient
in its associated zero-cycle, even with nilpotents. -/
theorem fibre_support (M : Type) [Field M] [Algebra M A] [Module.Finite M A]
    (j : space A ⟶ X) [IsClosedImmersion j] (x : space A) :
    ∃ z : ClosedPoint X, z.val = j x ∧ 0 < coeff z (fibreCycle M A j) := by
  classical
  haveI : IsArtinianRing A := isArtinian_of_tower M inferInstance
  let r : MaximalSpectrum A :=
    ⟨x.asIdeal,(IsArtinianRing.isPrime_iff_isMaximal _).mp x.isPrime⟩
  let t (a : MaximalSpectrum A) := ZeroCycles.imagePoint (residueImmersion A j a)
    (ZeroCycles.Localization.fieldPoint (PrincipalDegree.Residue A a))
  letI : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  have hr : r ∈ points M A := Finset.mem_univ _
  have hx : (t r).val = j x := by
    change j (PrimeSpectrum.comap (Ideal.Quotient.mk r.asIdeal)
      (IsLocalRing.closedPoint (PrincipalDegree.Residue A r))) = j x
    apply congrArg j
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal]
    change Ideal.comap _ (IsLocalRing.maximalIdeal _) = _
    rw [IsLocalRing.maximalIdeal_eq_bot,← RingHom.ker_eq_comap_bot,Ideal.mk_ker]
  refine ⟨t r,hx,?_⟩
  change 0 < coeff (t r) (∑ a ∈ points M A, PrincipalDegree.multiplicity a • point (t a))
  rw [map_sum]
  apply Finset.sum_pos' _ ⟨r,hr,?_⟩
  · intro a _
    rw [map_nsmul,coeff_point]
    split <;> simp
  rw [map_nsmul,coeff_point,if_pos rfl,nsmul_eq_mul,mul_one]
  exact_mod_cast length_pos r

/-- Nonzero coefficients of a sum of field points can only occur at one
of their images. -/
theorem sum_support [JacobsonSpace X] {ι : Type} [Fintype ι]
    {B : ι → Type} [∀ i, Field (B i)] (u : ∀ i, space (B i) ⟶ X)
    [∀ i, LocallyOfFiniteType (u i)] (z : ClosedPoint X)
    (h : coeff z (∑ i, ofFieldPoint (u i)) ≠ 0) : ∃ i, z.val ∈ Set.range (u i) := by
  classical
  by_contra! h'
  apply h
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [ofFieldPoint,push_point,map_nsmul,coeff_point,if_neg,smul_zero]
  intro e
  apply h' i
  exact ⟨(specPoint (B i)).val,congrArg Subtype.val e⟩

/-- If the sum of field-point cycles equals an embedded finite fibre,
every geometric point of the fibre comes from some geometric field point. -/
theorem covered [JacobsonSpace X] {ι : Type} [Fintype ι]
    {B : ι → Type} [∀ i, Field (B i)] (u : ∀ i, space (B i) ⟶ X)
    [∀ i, LocallyOfFiniteType (u i)] (M : Type) [Field M] [Algebra M A] [Module.Finite M A]
    (j : space A ⟶ X) [IsClosedImmersion j] (h : ∑ i, ofFieldPoint (u i) = fibreCycle M A j)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (w : space Ω ⟶ space A) :
    ∃ (i : ι) (e : space Ω ⟶ space (B i)), e ≫ u i = w ≫ j := by
  obtain ⟨z,hz,hp⟩ := fibre_support M j (w (IsLocalRing.closedPoint Ω))
  rw [← h] at hp
  obtain ⟨i,hi⟩ := sum_support u z hp.ne'
  rw [hz] at hi
  exact ⟨i,Gabber.Twist.Weight.Fibre.lift_geometric (u i) (w ≫ j) hi⟩

end
end ConjectureE.Transfer.SymmetricMap
