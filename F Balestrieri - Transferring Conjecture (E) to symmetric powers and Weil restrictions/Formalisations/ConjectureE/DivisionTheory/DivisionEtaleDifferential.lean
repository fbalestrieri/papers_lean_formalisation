import ConjectureE.DivisionTheory.DivisionEtaleInvariant
import ConjectureE.DivisionTheory.DivisionEtaleInertia
import ConjectureE.DivisionTheory.DivisionDerivative

/-! # Extending derivations through a tame fixed ring -/

namespace ConjectureE.DivisionTheory.Division
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open scoped nonZeroDivisors TensorProduct KaehlerDifferential
open IsLocalRing
variable {k K L : Type} [Field k] [Field K] [Field L]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

variable [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L]
local notation "S₀" => integralClosure R L

variable [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R K] [IsGalois K L]
    [Algebra k L] (D : Derivation k L L) (hD : ∀ a : R, IsIntegral R (D (algebraMap R L a)))
    (H : Subgroup (Gal(L/K))) (q : Ideal (integralClosure R L)) [q.IsPrime]

omit [IsDomain R] in
include hD in
theorem derivative_single (z : S₀) (hz : z ∈ fixedSubgroup R H)
    (hs : ∀ σ ∉ H, actClosure R σ z - z ∉ q) :
    ∃ a : S₀, a ∉ q ∧ IsIntegral R (D z.val * a.val) := by
  let s := closureOrbit (K := K) ⊤ z
  have he : z ∈ s := self_mem_closureOrbit _ _
  have hh (x : S₀) (hx : x ∈ s) (h : x ≠ z) : z-x ∉ q := by
    obtain ⟨σ,_,rfl⟩ := mem_closureOrbit.mp hx
    have hu : σ ∉ H := fun h' => h (hz σ h')
    intro hm
    exact hs σ hu (by simpa only [neg_sub] using q.neg_mem hm)
  exact ⟨_,rootsPoly_unit he hh,
    integral_derivative D hD z (rootsPoly s) (orbit_coeff (K := K) z) (rootsPoly_zero he)⟩

omit [IsDomain R] in
include hD in
theorem derivative_local [CharZero (S₀ ⧸ q)] (h : Inertia H q)
    (b : S₀) (hb : b ∈ fixedSubgroup R H) :
    ∃ a : S₀, a ∉ q ∧ IsIntegral R (D b.val * a.val) := by
  obtain ⟨z,hz,hz'⟩ := separate_fixed H q h b hb
  obtain ⟨a,ha,ha'⟩ := derivative_single D hD H q z hz (fun σ hσ => (hz' σ hσ).1)
  obtain ⟨c,hc,hc'⟩ := derivative_single D hD H q (z+b) ((fixedSubgroup R H).add_mem hz hb)
    (fun σ hσ => (hz' σ hσ).2)
  have he : D b.val * (a*c).val =
      D (z+b).val * c.val * a.val - D z.val * a.val * c.val := by
    change D b.val * (a.val*c.val) =
      D (z.val+b.val) * c.val * a.val - D z.val * a.val * c.val
    rw [map_add]
    ring
  exact ⟨a*c,Ideal.IsPrime.mul_notMem ‹_› ha hc,he.symm ▸
    (hc'.mul a.property).sub (ha'.mul c.property)⟩

include hD in
theorem derivative_global [CharZero k] [Algebra k R] [Algebra.FiniteType k R]
    (h : ∀ (q : Ideal S₀) [q.IsPrime], q.height = 1 → Inertia H q)
    (b : S₀) (hb : b ∈ fixedSubgroup R H) : IsIntegral R (D b.val) := by
  apply integral_height (K := K) k
  intro q hq hq'
  letI : Algebra k (integralClosure R L) := Algebra.compHom _ (algebraMap k R)
  haveI := Algebra.charZero_of_charZero k (integralClosure R L ⧸ q)
  exact derivative_local D hD H q (h q hq') b hb

end
end ConjectureE.DivisionTheory.Division
