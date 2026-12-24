import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.HopkinsLevitzki

/-! # Lengths at the generic points of a nonreduced curve

At a minimal prime the localization of a noetherian ring is Artinian.
The length of a finite module there is additive in short exact sequences.
Applied to a prime cyclic quotient it counts that prime in a prime filtration.
-/
open TensorProduct AlgebraTensorModule
namespace ConjectureEGeometry.GenericMultiplicity
noncomputable section
universe u v w z
variable {R : Type u} [CommRing R] (p : minimalPrimes R)
local instance : p.val.IsPrime := p.property.isPrime
local notation "S" => Localization.AtPrime p.val

/-- The generic multiplicity of M on the component indexed by p. -/
def localLength (M : Type v) [AddCommGroup M] [Module R M] : ℕ∞ := Module.length S (S ⊗[R] M)

variable {M : Type v} {N : Type w} {P : Type z} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

theorem localLength_congr (e : M ≃ₗ[R] N) : localLength p M = localLength p N :=
  (e.baseChange R S M N).length_eq

theorem localLength_self : localLength p R = Module.length S S :=
  (AlgebraTensorModule.rid R S S).length_eq

theorem localLength_add (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hf : Function.Injective f)
    (hg : Function.Surjective g) (ex : Function.Exact f g) :
    localLength p N = localLength p M + localLength p P :=
  Module.length_eq_add_of_exact (AlgebraTensorModule.lTensor S S f) (AlgebraTensorModule.lTensor S S g)
    (Module.Flat.lTensor_preserves_injective_linearMap f hf) (LinearMap.lTensor_surjective S hg)
    (Module.Flat.lTensor_exact S ex)

theorem localLength_ne_top [IsNoetherianRing R] [Module.Finite R M] : localLength p M ≠ ⊤ := by
  haveI : IsNoetherianRing S := IsLocalization.isNoetherianRing p.val.primeCompl S inferInstance
  haveI : IsArtinianRing S := isArtinianRing_iff_krullDimLE_zero.mpr <| Ring.krullDimLE_iff.mpr (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.val S, Ideal.height_eq_zero_iff.mpr p.property]
    norm_num)
  exact Module.length_ne_top_iff.mpr (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance,inferInstance⟩)

theorem localLength_primeQuotient (q : PrimeSpectrum R) [Decidable (p.val = q.asIdeal)] :
    localLength p (R ⧸ q.asIdeal) = if p.val = q.asIdeal then 1 else 0 := by
  unfold localLength
  rw [← (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S q.asIdeal).toLinearEquiv.length_eq]
  split_ifs with h
  · rw [← h, IsLocalization.AtPrime.map_eq_maximalIdeal p.val S]
    haveI : IsSimpleModule S (S ⧸ IsLocalRing.maximalIdeal S) := isSimpleModule_iff_quot_maximal.mpr
      ⟨_,IsLocalRing.maximalIdeal.isMaximal S,⟨LinearEquiv.refl _ _⟩⟩
    exact Module.length_eq_one S _
  · have ne : ¬ q.asIdeal ≤ p.val := fun le => h (le_antisymm (p.property.2 ⟨q.isPrime,bot_le⟩ le) le)
    have hm : q.asIdeal.map (algebraMap R S) = ⊤ :=
      IsLocalization.map_eq_top_of_not_subset p.val.primeCompl S (fun hq => ne (fun x hx => Classical.byContradiction (fun h => hq hx h)))
    rw [hm]
    exact Module.length_eq_zero

theorem localLength_quotientEquiv (q : PrimeSpectrum R) (e : M ≃ₗ[R] R ⧸ q.asIdeal)
    [Decidable (p.val = q.asIdeal)] :
    localLength p M = if p.val = q.asIdeal then 1 else 0 :=
  (localLength_congr p e).trans (localLength_primeQuotient p q)

end
end ConjectureEGeometry.GenericMultiplicity
