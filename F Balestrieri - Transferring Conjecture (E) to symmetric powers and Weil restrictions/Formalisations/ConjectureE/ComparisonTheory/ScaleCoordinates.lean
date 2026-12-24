import ConjectureE.GeometricCohomology.FlatProjection

/-! # An invertible common factor preserves regularity at a zero -/

namespace ConjectureE.ComparisonTheory.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open ConjectureE.Projection
variable {k A D : Type} [Field k] [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    {n : ℕ}

local notation "Poly" i:arg => MvPolynomial (Fin i) k
local notation "evals" => MvPolynomial.aeval (R := k)

variable {ι J : Type} [Fintype ι] [Fintype J]

open KaehlerDifferential IsLocalRing
open scoped KaehlerDifferential TensorProduct

variable {L : Type} [CommRing L] [IsLocalRing L] [Algebra k L]

theorem scale (v w : ι → L) (hv : (evals v).toRingHom.FormallyEtale)
    (b : L) (hb : IsUnit b) (c e : ι → k)
    (hc : ∀ i, v i - algebraMap k L (c i) ∈ maximalIdeal L)
    (hw : ∀ i, w i = b * (v i - algebraMap k L (c i)) + algebraMap k L (e i)) :
    (evals w).toRingHom.FormallyEtale := by
  obtain ⟨B,hB⟩ := coordinate_basis v hv
  haveI := coordinate_smooth v hv
  let f := evals w
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial ι k) L :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  apply etale_of_bijective k (MvPolynomial ι k) L
  apply bijective_near_basis ((mvPolynomialBasis k ι).baseChange L) (hb.unit • B)
  intro i
  have hx : algebraMap (MvPolynomial ι k) L (MvPolynomial.X i) = w i := MvPolynomial.aeval_X _ _
  rw [Module.Basis.baseChange_apply,mvPolynomialBasis_apply,mapBaseChange_tmul,
    one_smul,map_D,hx,Module.Basis.smul_apply,hB,hw,map_add,Derivation.map_algebraMap,add_zero,Derivation.leibniz,
    map_sub,Derivation.map_algebraMap,sub_zero]
  change b • KaehlerDifferential.D k L (v i) + _ - b • KaehlerDifferential.D k L (v i) ∈ _
  rw [add_sub_cancel_left]
  exact Submodule.smul_mem_smul (hc i) Submodule.mem_top

end
end ConjectureE.ComparisonTheory.Projection
