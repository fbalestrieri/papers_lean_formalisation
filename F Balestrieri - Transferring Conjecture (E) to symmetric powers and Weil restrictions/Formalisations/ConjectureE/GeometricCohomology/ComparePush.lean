import ConjectureE.GeometricCohomology.CompareScalar
import ConjectureE.GeometricCohomology.PushFundamental

/-! # Compatibility of residue field transport with the fundamental group functor -/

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

variable [IsAlgClosed Ω] {a : Spec (.of Ω) ⟶ V} {b : Spec (.of E) ⟶ V}
    (i : V ⟶ U) (ha : a ≫ i = η) (hb : b ≫ i = θ)
    (e : Ω →+* E) (he : spec e ≫ η = θ) (he' : spec e ≫ a = b)

theorem scalar_project (C : Cover U) (x : Points (C.over i) a) :
    transport (scalar e he) C (C.project i ha x) =
      C.project i hb (transport (scalar e he') (C.over i) x) := by
  apply Subtype.ext
  rw [scalar_val]
  change spec e ≫ x.val ≫ pullback.fst C.p i =
    (transport (scalar e he') (C.over i) x).val ≫ pullback.fst C.p i
  rw [scalar_val,Category.assoc]

theorem descend_push (g : Fundamental b) :
    descend e he (pushFundamental i hb g) =
      pushFundamental i ha (descend e he' g) := by
  apply Iso.ext
  apply NatTrans.ext
  funext C
  apply FintypeCat.hom_ext
  intro z
  change onFibre C (descend e he (pushFundamental i hb g)) z =
    onFibre C (pushFundamental i ha (descend e he' g)) z
  obtain ⟨x,rfl⟩ := (C.project i ha).surjective z
  apply (transport (scalar e he) C).injective
  rw [action_project,descend_apply,scalar_project i ha hb e he he',
    scalar_project i ha hb e he he',descend_apply,action_project]

end
end ConjectureE.EtaleScheme.Comparison
