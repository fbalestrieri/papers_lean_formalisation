import ConjectureE.EtaleScheme.FibreActionKernel

/-! # Change of algebraically closed residue field for the étale fibre functor -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.EtaleScheme.Comparison
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal
variable {U V X Y D R : Scheme.{0}} {Ω E k : Type} [Field Ω] [Field E] [Field k]
    {η : Spec (.of Ω) ⟶ U} {θ : Spec (.of E) ⟶ U}

variable [IsAlgClosed Ω] (e : Ω →+* E) (he : spec e ≫ η = θ)

omit [IsAlgClosed Ω] in
theorem identity_point (η : Spec (.of Ω) ⟶ U) : spec (algebraMap Ω Ω) ≫ η = η := by
  change Spec.map (𝟙 (.of Ω)) ≫ η = η
  rw [Spec.map_id,Category.id_comp]

/-- Scalar extension on all lifts to finite étale schemes. The inverse
is unique because Ω is algebraically closed. -/
def scalar : fibreFunctor η ≅ fibreFunctor θ := by
  letI := e.toAlgebra
  let φ := (Algebra.ofId Ω E).comp (integralClosure Ω Ω).val
  exact pathFromChart η (identity_point η) he
    (EtaleFibre.pathOfIso (EtaleFibre.pathOfReduction φ))

theorem scalar_val (C : Cover U) (x : Points C η) :
    (transport (scalar e he) C x).val = spec e ≫ x.val := by
  obtain ⟨y,rfl⟩ := (C.pointEquiv η (identity_point η)).surjective x
  letI := e.toAlgebra
  let φ := (Algebra.ofId Ω E).comp (integralClosure Ω Ω).val
  let z := EtaleFibre.reducePoint φ (C.model η)
  change (C.pointEquiv η he (z ((C.pointEquiv η (identity_point η)).symm
    (C.pointEquiv η (identity_point η) y)))).val = _
  rw [Equiv.symm_apply_apply]
  change spec (z y).toRingHom ≫ C.inc η = spec e ≫ spec y.toRingHom ≫ C.inc η
  rw [← Category.assoc,spec_comp]
  rfl

def descend : Fundamental θ →* Fundamental η :=
  (Aut.autMulEquivOfIso (scalar e he)).symm.toMonoidHom

theorem descend_apply (C : Cover U) (g : Fundamental θ) (a : Points C η) :
    transport (scalar e he) C (onFibre C (descend e he g) a) =
      onFibre C g (transport (scalar e he) C a) :=
  (transport (scalar e he) C).apply_symm_apply _

end
end ConjectureE.EtaleScheme.Comparison
