import ConjectureE.GeometricCohomology.RegularTransfer
import ConjectureE.GeometricCohomology.RegularTensor
import Mathlib.RingTheory.Ideal.GoingUp

/-! # Freeness at a finite fibre -/

namespace ConjectureE.GeometricCohomology.Parameters
noncomputable section

open RingTheory.Sequence IsLocalRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {x y : R} {u v : List R}

variable {S : Type} [CommRing S] [Algebra R S] [Module.Finite R S]
    [IsNoetherianRing R] [Algebra ℚ S]

theorem local_free [IsLocalRing R] {w : List S}
    (hu : Ideal.ofList u = maximalIdeal R)
    (hw : IsWeaklyRegular S w) (hlen : w.length = u.length)
    (hle : Ideal.ofList w ≤ (maximalIdeal R).map (algebraMap R S)) : Module.Free R S := by
  haveI := IsNoetherianRing.of_finite R S
  have hj : (maximalIdeal R).map (algebraMap R S) ≤ (⊥ : Ideal S).jacobson := by
    refine le_sInf fun J hJ => ?_
    haveI : J.IsMaximal := hJ.2
    exact Ideal.map_le_iff_le_comap.mpr
      (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal J)).symm.le
  haveI := Module.finitePresentation_of_finite R S
  apply free _ hu
  rw [← isWeaklyRegular_map_algebraMap_iff S S]
  refine transfer hw ?_ (hle.trans hj) (by simpa using hlen) ?_
  · rw [← Ideal.map_ofList, hu]
    exact hj
  · rw [← Ideal.map_ofList, hu]
    exact hle.trans le_sup_left

variable (p : Ideal R) [p.IsMaximal]

abbrev fibreLocal (S : Type) [CommRing S] [Algebra R S] :=
  Localization (Algebra.algebraMapSubmonoid S p.primeCompl)

theorem flat_at {w : List S}
    (hu : Ideal.ofList u = p)
    (hw : IsWeaklyRegular S w) (hlen : w.length = u.length)
    (hle : Ideal.ofList w ≤ p.map (algebraMap R S)) : Module.Flat R (fibreLocal p S) := by
  let L := Localization.AtPrime p
  let B := fibreLocal p S
  let M := p.primeCompl
  haveI : IsLocalization (M.map (algebraMap R S)) B :=
    inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid S M)
      (Localization (Algebra.algebraMapSubmonoid S M)))
  let f : L →+* B := IsLocalization.map B (algebraMap R S) (Submonoid.le_comap_map M)
  letI := f.toAlgebra
  have he : f.comp (algebraMap R L) = (algebraMap S B).comp (algebraMap R S) :=
    IsLocalization.map_comp M.le_comap_map
  haveI : IsScalarTower R L B := IsScalarTower.of_algebraMap_eq'
    ((IsScalarTower.algebraMap_eq R S B).trans he.symm)
  haveI : Module.Finite L B := Module.Finite.of_isLocalization R S M
  haveI : Algebra ℚ B := ((algebraMap S B).comp (algebraMap ℚ S)).toAlgebra
  have e : Ideal.ofList (u.map (algebraMap R L)) = maximalIdeal L := by
    rw [← Ideal.map_ofList, hu]
    exact Localization.AtPrime.map_eq_maximalIdeal
  have h : Ideal.ofList (w.map (algebraMap S B)) ≤ (maximalIdeal L).map f := by
    rw [← Ideal.map_ofList, ← e, ← Ideal.map_ofList, hu, Ideal.map_map]
    refine le_trans (Ideal.map_mono hle) ?_
    rw [Ideal.map_map, he]
  haveI : Module.Free L B :=
    local_free e (hw.of_isLocalization B (Algebra.algebraMapSubmonoid S M))
      (by simpa using hlen) h
  haveI : Module.Flat R L := IsLocalization.flat _ M
  exact Module.Flat.trans R L B

/-- Local criterion using a regular sequence inside each finite fibre
ideal, with the same length as a generating list for the base point. -/
theorem flat_of_sequences
    (h : ∀ (m : Ideal R) [m.IsMaximal], ∃ (u : List R) (w : List S),
      Ideal.ofList u = m ∧ IsWeaklyRegular S w ∧ w.length = u.length ∧
        Ideal.ofList w ≤ m.map (algebraMap R S)) : Module.Flat R S := by
  apply Module.flat_of_isLocalized_maximal (R := R) R S (fun m _ => fibreLocal m S)
    (fun m _ => (IsScalarTower.toAlgHom R S (fibreLocal m S)).toLinearMap)
  intro m hm
  obtain ⟨_, _, hu, hw, hlen, hle⟩ := h m
  exact flat_at m hu hw hlen hle

end
end ConjectureE.GeometricCohomology.Parameters
