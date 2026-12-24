import ConjectureEGeometry.ChowPrincipalNormStalk

/-! # Realizing ideal cycles on an affine scheme

A maximal ideal determines a closed point through its residue field. The
coefficient at that point is the coefficient of the ideal in the original
formal sum.
-/
open AlgebraicGeometry CategoryTheory UniqueFactorizationMonoid
namespace ConjectureEGeometry.ChowPrincipalNorm
open ZeroCycles
noncomputable section
universe u
variable (R : Type u) [CommRing R]
attribute [local instance] Ideal.Quotient.field Classical.propDecidable FractionRing.liftAlgebra

private abbrev immersion (P : Ideal R) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P))

private instance (P : Ideal R) : IsClosedImmersion (immersion R P) :=
  IsClosedImmersion.spec_of_quotient_mk (R := .of R) P

/-- The residue field quotient represents the actual closed point of Spec R. -/
def realize : FreeAbelianGroup (Ideal R) →+ ZeroCycles.Cycle (Spec (.of R)) :=
  FreeAbelianGroup.lift fun (P : Ideal R) => if h : P.IsMaximal then
    letI := h
    pushforward (immersion R P) (point (Localization.fieldPoint (R ⧸ P))) else 0

private theorem realize_max (P : Ideal R) [h : P.IsMaximal] :
    realize R (.of P) = pushforward (immersion R P) (point (Localization.fieldPoint (R ⧸ P))) := by
  simp [realize,h]

private theorem quotient_image (P : Ideal R) [P.IsMaximal] :
    ((imagePoint (immersion R P) (Localization.fieldPoint (R ⧸ P))).val : PrimeSpectrum R).asIdeal = P := by
  let x := (Localization.fieldPoint (R ⧸ P)).val
  have eq : x = (⊥ : PrimeSpectrum (R ⧸ P)) := Subsingleton.elim _ _
  change Ideal.comap (Ideal.Quotient.mk P) x.asIdeal = P
  rw [eq]; exact Ideal.mk_ker

theorem coeff_realize (z : FreeAbelianGroup (Ideal R)) (x : ClosedPoint (Spec (.of R))) :
    FreeAbelianGroup.coeff x (realize R z) = FreeAbelianGroup.coeff (x.val : PrimeSpectrum R).asIdeal z := by
  classical
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of P =>
    have hx : (x.val : PrimeSpectrum R).asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp x.property
    by_cases h : P.IsMaximal
    · haveI := h
      rw [realize_max, pushforward_point, Localization.multiplicity_closedImmersion, one_smul]
      have eq : imagePoint (immersion R P) (Localization.fieldPoint (R ⧸ P)) = x ↔ P = (x.val : PrimeSpectrum R).asIdeal :=
        ⟨fun e => (quotient_image R P).symm.trans (congrArg (fun y : ClosedPoint (Spec (.of R)) => (y.val : PrimeSpectrum R).asIdeal) e),
         fun e => Subtype.ext (PrimeSpectrum.ext ((quotient_image R P).trans e))⟩
      simp only [FreeAbelianGroup.coeff,point,AddMonoidHom.comp_apply,FreeAbelianGroup.toFinsupp_of,Finsupp.applyAddHom_apply,Finsupp.single_apply,eq]
    · have ne : P ≠ (x.val : PrimeSpectrum R).asIdeal := fun e => h (e ▸ hx)
      simp [realize,h,FreeAbelianGroup.coeff,ne]
  | neg P ih => simpa only [map_neg] using congrArg Neg.neg ih
  | add a b ha hb => simp only [map_add,ha,hb]

variable (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S]

abbrev finiteSpecMap := Spec.map (CommRingCat.ofHom (algebraMap R S))
instance : IsFinite (finiteSpecMap R S) := (IsFinite.SpecMap_iff _).mpr ((RingHom.finite_algebraMap ..).mpr inferInstance)

end
end ConjectureEGeometry.ChowPrincipalNorm
