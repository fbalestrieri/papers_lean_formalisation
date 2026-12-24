import ConjectureE.SymmetricModels.Orbit

/-! # Characterising distinct tuples by the discriminant -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open AffineSymmetricPower ProjectiveQuotient SymmetricPowerCharts
attribute [local instance] MvPolynomial.gradedAlgebra
namespace Atlas
variable {σ ι : Type} [Fintype ι] [DecidableEq ι] (p : X ⟶ space k)
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]

variable [Algebra k A]
local notation "B₀" => ProductAlgebra k A ι

theorem discriminant_iff (z : B₀ →+* L) (a : A) :
    z (discriminant (k := k) (ι := ι) a).val ≠ 0 ↔
      Function.Injective (fun i => z (coord k A ι i a)) := by
  change z (∏ j : ι, ∏ i ∈ Finset.univ.erase j, (coord k A ι j a - coord k A ι i a)) ≠ 0 ↔ _
  simp only [map_prod,map_sub,ne_eq,Finset.prod_eq_zero_iff,Finset.mem_erase,Finset.mem_univ,
    and_true,true_and,sub_eq_zero,not_exists,not_and]
  constructor
  · intro h j i e
    by_contra ht
    exact h j i (Ne.symm ht) e
  intro h j i hij e
  exact hij (h e).symm

theorem chart_distinct [Infinite k] (x : space L ⟶ space B₀) (t : space L) :
    (x ≫ forget k A ι) t ∈ configurationOpen k A ι ↔
      Function.Injective (fun i => x ≫ projection k A ι i) := by
  let z := (Spec.preimage x).hom
  have hz : spec z = x := Spec.map_preimage _
  letI : Algebra k L := (z.comp (algebraMap k B₀)).toAlgebra
  let u (i : ι) : A →ₐ[k] L := {
    z.comp (coord k A ι i).toRingHom with
    commutes' := fun c => congrArg z ((coord k A ι i).commutes c) }
  have hu (i) : x ≫ projection k A ι i = spec (u i).toRingHom := by
    rw [← hz,projection,spec_comp]
  change _ ∈ ⨆ a : A, PrimeSpectrum.basicOpen (discriminant (k := k) (ι := ι) a) ↔ _
  rw [TopologicalSpace.Opens.mem_iSup]
  have hi (a : A) : (x ≫ forget k A ι) t ∈
      PrimeSpectrum.basicOpen (discriminant (k := k) (ι := ι) a) ↔
      Function.Injective (fun i => u i a) := by
    rw [← hz,show t = (⊥ : PrimeSpectrum L) from Subsingleton.elim _ _]
    exact discriminant_iff z a
  simp only [hi,hu]
  constructor
  · rintro ⟨a,ha⟩ i j e
    exact ha (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective e)) a)
  intro h
  exact exists_separating_element u (fun i j e => h (congrArg (fun z => spec z.toRingHom) e))

end Atlas
end
end ConjectureE.Symmetric
