import ConjectureE.Weil.WeilBrauer

/-! # Embeddings and factors of a tensor algebra -/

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

variable [CharZero k] [Module.Finite k K] [Algebra k Ω] [Algebra L Ω] [IsScalarTower k L Ω]

local notation "J" => Localization.Factor k L K
local notation "B" => Localization.FactorField k L K

def tensorPoint (a : (Σ j : J, B j →ₐ[L] Ω)) : L ⊗[k] K →ₐ[L] Ω :=
  a.2.comp (Ideal.Quotient.mkₐ L a.1.asIdeal)

omit [CharZero k] [Module.Finite k K] [Algebra k Ω] [IsScalarTower k L Ω] in
theorem tensorPoint_kernel (j : J) (a : B j →ₐ[L] Ω) :
    RingHom.ker (tensorPoint ⟨j,a⟩) = j.asIdeal := by
  change RingHom.ker (a.toRingHom.comp (Ideal.Quotient.mk j.asIdeal)) = _
  rw [RingHom.ker_comp_of_injective _ a.injective,Ideal.mk_ker]

omit [CharZero k] [Algebra k Ω] [IsScalarTower k L Ω] in
theorem tensorPoint_bijective :
    Function.Bijective (tensorPoint (k := k) (K := K) (L := L) (Ω := Ω)) := by
  constructor
  · rintro ⟨j,a⟩ ⟨i,b⟩ h
    have e : j = i := MaximalSpectrum.ext ((tensorPoint_kernel j a).symm.trans
      ((congrArg RingHom.ker h).trans (tensorPoint_kernel i b)))
    subst i
    have hab : a = b := by
      ext x
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact DFunLike.congr_fun h r
    rw [hab]
  · intro f
    haveI : IsArtinianRing (L ⊗[k] K) := isArtinian_of_tower L inferInstance
    let j : J := ⟨RingHom.ker f,(IsArtinianRing.isPrime_iff_isMaximal _).mp
      (RingHom.ker_isPrime f)⟩
    exact ⟨⟨j,Ideal.Quotient.liftₐ j.asIdeal f (fun _ hx => hx)⟩,rfl⟩

def factorEquiv : (Σ j : J, B j →ₐ[L] Ω) ≃ (K →ₐ[k] Ω) :=
  (Equiv.ofBijective tensorPoint tensorPoint_bijective).trans (AlgHom.liftEquiv k L K Ω).symm

end
end ConjectureE.Weil
