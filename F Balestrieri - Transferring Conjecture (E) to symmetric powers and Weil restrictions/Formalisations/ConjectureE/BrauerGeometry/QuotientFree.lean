import ConjectureE.BrauerGeometry.QuotientIntegral
import ConjectureE.BrauerGeometry.QuotientOrbit

/-! # Discriminants and smooth neighbourhoods of the free locus -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Quotient
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal SheafLift
open AffineSymmetricPower ProjectiveQuotient SymmetricPowerCharts ProjectiveSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ ι : Type} [Field k] {X V T U Y Z S : Scheme.{0}} {m : ℕ}
    [Fintype ι] [DecidableEq ι] (p : X ⟶ space k)
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))

variable {A : Type} [CommRing A] [Algebra k A] [Infinite k]
local notation "G" => Equiv.Perm ι
local notation "W" => ProductAlgebra k A ι
local notation "D" => invariantRing k A ι

theorem separating_orbit {L : Type} [Field L] (z : W →+* L)
    (a : A) (ha : z (discriminant (k := k) (ι := ι) a).val ≠ 0) :
    ∃ b : W, Function.Injective (fun σ : G => permute σ b) ∧
      z (orbitDiscriminant b).val ≠ 0 := by
  letI : Algebra k L := (z.comp (algebraMap k W)).toAlgebra
  let y : W →ₐ[k] L := { z with commutes' _ := rfl }
  let t (σ : G) := y.comp (permute σ)
  have he : Function.Injective t := by
    intro σ τ e
    ext j
    apply (Symmetric.Atlas.discriminant_iff z a).mp ha
    have H := DFunLike.congr_fun e (coord k A ι j a)
    change z (permute σ _) = z (permute τ _) at H
    rwa [permute_coord,permute_coord] at H
  obtain ⟨b,hb⟩ := exists_separating_element t he
  refine ⟨b,fun σ τ e => hb (congrArg z e),?_⟩
  let v : ProductAlgebra k W G →+* L := z.comp
    (orbit (k := k) (A := A) (ι := ι)).toRingHom
  change v (discriminant (k := k) (ι := G) b).val ≠ 0
  rw [Symmetric.Atlas.discriminant_iff]
  simpa only [v,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
    orbit,coord,evaluate_single] using hb

theorem affine_free [IsDomain (ProductAlgebra k A ι)] [Algebra.Smooth k (ProductAlgebra k A ι)]
    [Algebra.FiniteType k (invariantRing k A ι)]
    (x : space W) (hx : Symmetric.Atlas.forget k A ι x ∈ configurationOpen k A ι) :
    ∃ d : D, Symmetric.Atlas.forget k A ι x ∈ PrimeSpectrum.basicOpen d ∧
      Algebra.Smooth k (Localization.Away d) := by
  obtain ⟨a,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  let z := algebraMap W x.asIdeal.ResidueField
  have he (d : D) : Symmetric.Atlas.forget k A ι x ∈ PrimeSpectrum.basicOpen d ↔ z d.val ≠ 0 := by
    change d.val ∉ x.asIdeal ↔ _
    exact (congrArg (fun I : Ideal W => d.val ∉ I) x.asIdeal.ker_algebraMap_residueField).symm.to_iff
  obtain ⟨b,hb,h⟩ := separating_orbit z a ((he _).mp ha)
  exact ⟨orbitDiscriminant b,(he _).mpr h,orbit_smooth b hb⟩

omit [Infinite k] in
theorem ordered_prime (x : space D) : ∃ y : space W, Symmetric.Atlas.forget k A ι y = x := by
  have int : (algebraMap D W).IsIntegral :=
    (Algebra.IsInvariant.isIntegral D W G).isIntegral
  exact int.comap_surjective Subtype.val_injective x

end
end ConjectureE.BrauerGeometry.Quotient
