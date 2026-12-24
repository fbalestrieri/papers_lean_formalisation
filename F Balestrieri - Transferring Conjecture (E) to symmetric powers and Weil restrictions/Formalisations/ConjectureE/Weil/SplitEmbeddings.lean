import ConjectureE.Weil.FactorEmbeddings

/-! # Splitting over the specified embeddings -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Weil

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

open scoped TensorProduct
variable {k K L Ω : Type} [Field k] [Field K] [Field L] [Field Ω] [Algebra k K] [Algebra k L]

open ProjectiveWeil
variable [Algebra k Ω] [CharZero k] [Module.Finite k K] [IsAlgClosed Ω]

local notation "J" => Localization.Factor k Ω K
local notation "B" => Localization.FactorField k Ω K

def residualIso (j : J) : B j ≃ₐ[Ω] Ω :=
  (AlgEquiv.ofBijective (Algebra.ofId Ω _) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm

def splitIndex : J ≃ (K →ₐ[k] Ω) := by
  letI (j : J) : Unique (B j →ₐ[Ω] Ω) :=
    { default := (residualIso j).toAlgHom
      uniq := fun f => by
        ext x
        obtain ⟨y,rfl⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ω) (K := B j) |>.2 x
        exact (f.commutes y).trans ((residualIso j).toAlgHom.commutes y).symm }
  exact (Equiv.sigmaUnique J (fun j => B j →ₐ[Ω] Ω)).symm.trans factorEquiv

def splitEmbeddings : Ω ⊗[k] K ≃ₐ[Ω] ((K →ₐ[k] Ω) → Ω) :=
  splitting.trans (AlgEquiv.piCongrLeft' Ω (fun _ => Ω) splitIndex)

theorem splitEmbeddings_right (a : K →ₐ[k] Ω) (x : K) :
    splitEmbeddings (1 ⊗ₜ[k] x) a = a x := by
  obtain ⟨j,rfl⟩ := splitIndex.surjective a
  change splitting (1 ⊗ₜ[k] x) (splitIndex.symm (splitIndex j)) = _
  rw [Equiv.symm_apply_apply]
  rfl

def fieldMap (a : K →ₐ[k] Ω) : Spec (.of Ω) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom a.toRingHom)

theorem rho_eq (a : K →ₐ[k] Ω) : rho splitEmbeddings a = fieldMap a := by
  unfold rho summand splitStructure extensionStructure
  erw [Category.assoc,pullbackSpecIso_inv_snd,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (splitEmbeddings_right a)

end
end ConjectureE.Weil
