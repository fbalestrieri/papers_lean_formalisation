import ConjectureE.Brauer.LocalTrace
import ConjectureE.Brauer.BrauerProjection

/-! # Evaluation on the fundamental cycle of an Artin algebra

Decompose a finite algebra as a product of its localizations. Additivity
of transfer and the local formula give all the scheme-theoretic
multiplicities in the zero-cycle pairing, including in ramified fibres.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Brauer
open ZeroCycle
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

section Coproduct
local instance {S T : Scheme.{u}} (f : S ⟶ T) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] : PreservesFiniteColimits (etaleDirectImage f) :=
  finiteFlatDirectImage_exact f

variable {X Y : Scheme.{u}} (p : X ⟶ Y)
    {ι : Type u} [Fintype ι] {Z : ι → Scheme.{u}} (j : ∀ i, Z i ⟶ X)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    [∀ i, IsFinite (j i ≫ p)] [∀ i, Flat (j i ≫ p)]
    [∀ i, LocallyOfFinitePresentation (j i ≫ p)]

theorem cohomologicalTrace_coproduct (hc : IsColimit (Cofan.mk X j)) (n : ℕ)
    (b : Sheaf.H.{u} (multiplicativeGroup X) n) :
    finiteFlatCohomologicalTrace p n b =
      ∑ i, finiteFlatCohomologicalTrace (j i ≫ p) n (cohomologicalPullback (j i) n b) := by
  unfold finiteFlatCohomologicalTrace
  rw [finiteFlatNorm_coproduct p j hc]
  exact cohomologicalTransfer_componentSum p j _ _ _

theorem trace_coproduct (hc : IsColimit (Cofan.mk X j)) (b : Br X) :
    finiteFlatBrauerTrace p b =
      ∑ i, finiteFlatBrauerTrace (j i ≫ p) (brauerPullback (j i) b) := by
  apply Subtype.ext
  change finiteFlatCohomologicalTrace p 2 b.val = _
  rw [cohomologicalTrace_coproduct p j hc]
  exact (map_sum (AddCommGroup.torsion (Sheaf.H.{u} (multiplicativeGroup Y) 2)).subtype
    (fun i => finiteFlatBrauerTrace (j i ≫ p) (brauerPullback (j i) b)) Finset.univ).symm

end Coproduct

attribute [local instance] ZeroCycle.finite_over_base flat_over_field
variable (k : Type u) [Field k] [CharZero k]

theorem eval_closed {L : Type u} [Field L] [Algebra k L] [Module.Finite k L]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (j : Spec (.of L) ⟶ X) [IsClosedImmersion j] (e : j ≫ p = toBase k L) (a : Br X) :
    eval p (point (ZeroCycles.imagePoint j (ZeroCycles.Localization.fieldPoint L))) a =
      finiteFlatBrauerTrace (toBase k L) (brauerPullback j a) := by
  refine (BrauerFibreTrace.eval_field_immersion (transferValues k) p j a).trans ?_
  have h : (Spec.preimage (j ≫ p)).hom = algebraMap k L := by
    rw [e, toBase, Spec.preimage_map]
    rfl
  have hf : (algebraMap k L).Finite := RingHom.finite_algebraMap.mpr inferInstance
  rw [← show (transferValues k).value (Spec.preimage (j ≫ p)).hom (by rw [h]; exact hf) =
       finiteFlatBrauerTrace (toBase k L) from transfer_congr h (by rw [h]; exact hf) hf]

variable (A : Type u) [CommRing A] [IsArtinianRing A]

abbrev factorMap (q : PrimeSpectrum A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.AtPrime q.asIdeal)))

def artinCoproduct : IsColimit (Cofan.mk (Spec (.of A)) (factorMap A)) := by
  classical
  apply Nonempty.some
  apply (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).mpr
  let e := PrimeSpectrum.toPiLocalizationEquiv A
  let f := CommRingCat.ofHom e.toRingHom
  haveI : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr e.bijective
  have eq : Sigma.desc (factorMap A) = sigmaSpec
      (fun q : PrimeSpectrum A => CommRingCat.of (Localization.AtPrime q.asIdeal)) ≫ Spec.map f := by
    apply Sigma.hom_ext
    intro q
    rw [Sigma.ι_desc, ι_sigmaSpec_assoc, ← Spec.map_comp]; rfl
  change IsIso (Sigma.desc (factorMap A))
  rw [eq]; infer_instance

abbrev closedMap (q : PrimeSpectrum A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A q.asIdeal.ResidueField))

theorem closedMap_immersion (q : PrimeSpectrum A) : IsClosedImmersion (closedMap A q) := by
  haveI := IsArtinianRing.isMaximal_of_isPrime q.asIdeal
  exact IsClosedImmersion.spec_of_surjective _ q.asIdeal.algebraMap_residueField_surjective

omit [IsArtinianRing A] in
theorem closedMap_point (q : PrimeSpectrum A) (x : PrimeSpectrum q.asIdeal.ResidueField) :
    (closedMap A q) x = q := by
  apply PrimeSpectrum.ext
  have hx : x.asIdeal = ⊥ := Ideal.eq_bot_of_prime x.asIdeal
  rw [closedMap, Spec.map_apply, PrimeSpectrum.comap_asIdeal, hx]
  exact q.asIdeal.ker_algebraMap_residueField

variable [Algebra k A] [Module.Finite k A]

omit [IsArtinianRing A] [Module.Finite k A] [CharZero k] in
theorem factorMap_over (q : PrimeSpectrum A) :
    factorMap A q ≫ toBase k A = toBase k (Localization.AtPrime q.asIdeal) := by
  rw [factorMap, toBase, toBase, ← Spec.map_comp,
    IsScalarTower.algebraMap_eq k A (Localization.AtPrime q.asIdeal), CommRingCat.ofHom_comp]

omit [IsArtinianRing A] [Module.Finite k A] [CharZero k] in
theorem closedMap_over (q : PrimeSpectrum A) :
    closedMap A q ≫ toBase k A = toBase k q.asIdeal.ResidueField := by
  rw [closedMap, toBase, toBase, ← Spec.map_comp,
    IsScalarTower.algebraMap_eq k A q.asIdeal.ResidueField, CommRingCat.ofHom_comp]

omit [IsArtinianRing A] in
theorem closedMap_factor (q : PrimeSpectrum A) :
    closedMap A q =
      Spec.map (CommRingCat.ofHom (residue (Localization.AtPrime q.asIdeal))) ≫ factorMap A q := by
  rw [factorMap, ← Spec.map_comp]
  rfl

omit [CharZero k] in
theorem finite_factor (q : PrimeSpectrum A) : Module.Finite k (Localization.AtPrime q.asIdeal) :=
  Module.Finite.of_surjective
    (IsScalarTower.toAlgHom k A (Localization.AtPrime q.asIdeal)).toLinearMap
    (IsArtinianRing.localization_surjective q.asIdeal.primeCompl _)

attribute [local instance] finite_factor closedMap_immersion

theorem trace_factor (q : PrimeSpectrum A) (hq : IsClosed {q})
    (a : Br (Spec (.of A))) :
    finiteFlatBrauerTrace (toBase k (Localization.AtPrime q.asIdeal))
        (brauerPullback (factorMap A q) a) =
      (Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal)).toNat •
        eval (toBase k A) (point ⟨q,hq⟩) a := by
  haveI : Module.Finite k q.asIdeal.ResidueField :=
    Module.Finite.trans (Localization.AtPrime q.asIdeal) _
  have E := eval_closed k (toBase k A) (closedMap A q) (closedMap_over k A q) a
  have he : ZeroCycles.imagePoint (closedMap A q)
      (ZeroCycles.Localization.fieldPoint q.asIdeal.ResidueField) = ⟨q,hq⟩ :=
    Subtype.ext (closedMap_point A q _)
  rw [he, closedMap_factor, brauerPullback_comp] at E
  rw [E, trace_local]
  rfl

/-- The finite locally free trace to the ground field is evaluation
on the genuine fundamental cycle. -/
theorem eval_fundamental (a : Br (Spec (.of A))) :
    eval (toBase k A) (fundamental A) a = finiteFlatBrauerTrace (toBase k A) a := by
  letI := Fintype.ofFinite (PrimeSpectrum A)
  haveI : ∀ q, IsFinite (factorMap A q ≫ toBase k A) := by
    intro q; rw [factorMap_over]; infer_instance
  haveI : ∀ q, Flat (factorMap A q ≫ toBase k A) := by
    intro q; rw [factorMap_over]; infer_instance
  haveI : ∀ q, LocallyOfFinitePresentation (factorMap A q ≫ toBase k A) := by
    intro q; rw [factorMap_over]; infer_instance
  rw [trace_coproduct _ (factorMap A) (artinCoproduct A), fundamental,
    map_sum, AddMonoidHom.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro q _
  rw [trace_congr _ _ (factorMap_over k A q), map_nsmul, AddMonoidHom.nsmul_apply]
  exact (trace_factor k A q _ a).symm

end
end ConjectureE.Brauer
