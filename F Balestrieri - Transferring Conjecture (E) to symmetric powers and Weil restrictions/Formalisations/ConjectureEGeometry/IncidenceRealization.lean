import ConjectureEGeometry.IncidenceCycle
import ConjectureEGeometry.FiniteFibre

/-! # Equality of zero-cycles on the chart

The finite incidence fibre over the unordered point of a reduced cycle has
fundamental zero-cycle exactly the original formal sum of closed points.
-/
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u

variable {k C B : Type u} [Field k] [CommRing C] [Algebra k C] [CommRing B] [Algebra k B]
attribute [local instance] Ideal.Quotient.field

def affineClosedPoint (x : MaximalSpectrum C) : ZeroCycles.ClosedPoint (Spec (.of C)) :=
  ⟨x.toPrimeSpectrum, (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr x.isMaximal⟩

theorem residuePoint_on_chart (x : MaximalSpectrum B) :
    PrimeSpectrum.comap (Ideal.Quotient.mk x.asIdeal) (ZeroCycles.Localization.fieldPoint (Residue x)).val =
      x.toPrimeSpectrum := by
  let p : PrimeSpectrum (Residue x) := ⟨⊥, Ideal.isPrime_bot⟩
  have h : (ZeroCycles.Localization.fieldPoint (Residue x)).val = p := Subsingleton.elim _ _
  rw [h]
  exact PrimeSpectrum.ext (Ideal.mk_ker (I := x.asIdeal))

theorem localMultiplicity_one [IsArtinianRing B] [IsReduced B] (x : MaximalSpectrum B) :
    PrincipalDegree.multiplicity x = 1 := by
  let R := Localization.AtPrime x.asIdeal
  letI : Field R := (IsArtinianRing.isField_of_isReduced_of_isLocalRing R).toField
  change (Module.length R R).toNat = 1
  rw [Module.length_eq_one]; rfl

variable (k) (z : Finset (MaximalSpectrum C))
variable (h : C →ₐ[k] B) [Module.Finite k B]
variable (e : B ≃ₐ[k] ((x : z) → Residue x.val))
variable (he : ∀ a x, e (h a) x = Ideal.Quotient.mk x.val.asIdeal a)

omit [Module.Finite k B] in
include he in
private theorem support_comap (x : z) :
    PrimeSpectrum.comap h.toRingHom (PrimeSpectrum.comap e.toRingHom
      (PrimeSpectrum.sigmaToPi (fun u : z => Residue u.val) ⟨x, ⟨⊥, Ideal.isPrime_bot⟩⟩)) =
      x.val.toPrimeSpectrum := by
  apply PrimeSpectrum.ext
  ext a
  change e (h a) x = 0 ↔ a ∈ x.val.asIdeal
  rw [he, Ideal.Quotient.eq_zero_iff_mem]

omit [Module.Finite k B] in
private def supportSpectrumEquiv :
    z ≃ PrimeSpectrum B :=
  (Equiv.sigmaUnique z (fun x : z => PrimeSpectrum (Residue x.val))).symm.trans
    ((Equiv.ofBijective _ (PrimeSpectrum.sigmaToPi_bijective (fun x : z => Residue x.val))).trans
      (PrimeSpectrum.comapEquiv e.toRingEquiv.symm).toEquiv)

private def maximalEquiv [IsArtinianRing B] : PrimeSpectrum B ≃ MaximalSpectrum B where
  toFun p := ⟨p.asIdeal, Ideal.isMaximal_iff_isPrime.mpr p.isPrime⟩
  invFun x := x.toPrimeSpectrum
  left_inv _ := rfl
  right_inv _ := rfl

include he in
/-- If the finite incidence ring is the product of the original residue fields
over the chart, every multiplicity in its fundamental zero-cycle equals one. -/
theorem fibreCycle_reducedSupport (hs : Function.Surjective h) :
    let j := Spec.map (CommRingCat.ofHom h.toRingHom)
    letI : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ hs
    PrincipalDegree.fibreCycle k B j = ∑ x : z, ZeroCycles.point (affineClosedPoint x.val) := by
  classical
  let j := Spec.map (CommRingCat.ofHom h.toRingHom)
  letI : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ hs
  letI : IsArtinianRing B := isArtinian_of_tower k inferInstance
  letI : IsReduced B := isReduced_of_injective e e.injective
  letI : Fintype (MaximalSpectrum B) := Fintype.ofFinite _
  let b := (supportSpectrumEquiv k z e).trans (maximalEquiv (B := B))
  change (∑ x : MaximalSpectrum B, PrincipalDegree.multiplicity x • _) = _
  simp_rw [localMultiplicity_one, one_nsmul]
  rw [← Equiv.sum_comp b]
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg ZeroCycles.point
  apply Subtype.ext
  change PrimeSpectrum.comap h.toRingHom
    (PrimeSpectrum.comap (Ideal.Quotient.mk (b x).asIdeal) (ZeroCycles.Localization.fieldPoint (Residue (b x))).val) = _
  rw [residuePoint_on_chart]
  have eq : (b x).toPrimeSpectrum = PrimeSpectrum.comap e.toRingHom
      (PrimeSpectrum.sigmaToPi (fun u : z => Residue u.val) ⟨x, ⟨⊥, Ideal.isPrime_bot⟩⟩) := by
    change PrimeSpectrum.comap e.toRingHom (PrimeSpectrum.sigmaToPi _ ⟨x, _⟩) = _
    congr 3
    exact Subsingleton.elim _ _
  rw [eq]
  exact support_comap k z h e he x

section CyclePoint
variable {k K A : Type u} [Field k] [Field K] [CharZero k] [CharZero K] [Algebra k K]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
variable (K) (z : Finset (MaximalSpectrum (BaseChange k K A)))
variable (i : Fin (cycleDegree (C := BaseChange k K A) K z))
attribute [local instance] pointScalars markedAlgebra markedScalars
local notation "F" => geometricFibre (k := k) (A := A) (L := K) i

local instance finiteCycleFibre : Module.Finite K F := by
  obtain ⟨e, _⟩ := exists_supportEquiv K z i
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

theorem incidenceRestriction_surjective : Function.Surjective (incidenceRestriction K z i) := by
  obtain ⟨e, he⟩ := exists_supportEquiv K z i
  intro b
  obtain ⟨a, ha⟩ := supportRestriction_surjective K z (e b)
  exact ⟨a, e.injective ((he a).trans ha)⟩

abbrev cycleFibreImmersion := Spec.map (CommRingCat.ofHom (incidenceRestriction K z i).toRingHom)

local instance cycleFibreClosed : IsClosedImmersion (cycleFibreImmersion K z i) :=
  IsClosedImmersion.spec_of_surjective _ (incidenceRestriction_surjective K z i)

/-- The incidence scheme is the categorical fibre at the unordered K-point. -/
def cycleFibrePullbackIso :
    Limits.pullback (schemePointOfCycle K z)
      (markedProjection k A (Fin (cycleDegree K z)) i) ≅ Spec (.of F) :=
  pullbackSpecIso (invariantRing k A (Fin (cycleDegree K z))) K (markedRing k A _ i)

omit [CharZero k] in
@[reassoc] theorem cycleFibrePullbackIso_field :
    (cycleFibrePullbackIso K z i).inv ≫ Limits.pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap K F)) :=
  pullbackSpecIso_inv_fst' (invariantRing k A _) K (markedRing k A _ i)

omit [CharZero k] in
set_option maxHeartbeats 600000 in
theorem cycleFibrePullbackIso_evaluation :
    (cycleFibrePullbackIso K z i).inv ≫ Limits.pullback.snd _ _ ≫ markedPointMap k A _ i =
      cycleFibreImmersion K z i ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[k] BaseChange k K A).toRingHom) := by
  rw [← Category.assoc]
  have second : (cycleFibrePullbackIso K z i).inv ≫ Limits.pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        (markedRing k A _ i) →ₐ[invariantRing k A _] F).toRingHom) :=
    pullbackSpecIso_inv_snd (invariantRing k A _) K (markedRing k A _ i)
  rw [second, markedPointMap, cycleFibreImmersion, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext a
  change _ = (incidenceRestriction K z i) ((1 : K) ⊗ₜ[k] a)
  rw [incidenceRestriction, AlgHom.liftEquiv_tmul, one_smul]
  rfl

/-- The marked incidence fibre, evaluated on the rational point of the
degree-m symmetric power constructed from the cycle, gives exactly that
cycle in the free abelian group on the closed points of the chart over K. -/
theorem incidenceFibreCycle_eq :
    PrincipalDegree.fibreCycle K F (cycleFibreImmersion K z i) =
      ∑ x : z, ZeroCycles.point (affineClosedPoint x.val) := by
  obtain ⟨e, he⟩ := exists_supportEquiv K z i
  exact fibreCycle_reducedSupport K z (incidenceRestriction K z i) e
    (fun a x => congrFun (he a) x) (incidenceRestriction_surjective K z i)

end CyclePoint

end
end ConjectureEGeometry.AffineSymmetricPower
