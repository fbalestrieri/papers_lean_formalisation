import Mathlib.RingTheory.Etale.Field

/-! # A nonzero tangent direction at a non-generic closed point -/

namespace ConjectureE.Disc
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {F A L : Type} [Field F] [CommRing A] [Algebra F A] [Field L] [Algebra F L]
    (x : A →ₐ[F] L)

/-- A tangent direction normalized on one affine coordinate. -/
structure Tangent where
  d : A →+ L
  scalar : ∀ a, d (algebraMap F A a) = 0
  leibniz : ∀ a b, d (a*b) = x a * d b + x b * d a
  parameter : A
  vanishes : x parameter = 0
  normalized : d parameter = 1

theorem cotangent_element [IsDomain A] [IsNoetherianRing A]
    (hne : ¬ Function.Injective x) :
    ∃ a : A, x a = 0 ∧ a ∉ (RingHom.ker x.toRingHom)^2 := by
  let I := RingHom.ker x.toRingHom
  have ne : ¬ I ≤ I ^ 2 := by
    intro h
    have e : IsIdempotentElem I := by
      change I * I = I
      rw [← sq]
      exact le_antisymm (Ideal.pow_le_self two_ne_zero) h
    rcases (Ideal.isIdempotentElem_iff_eq_bot_or_top I (IsNoetherian.noetherian _)).mp e with h | h
    · exact hne ((RingHom.injective_iff_ker_eq_bot x.toRingHom).mpr h)
    · exact RingHom.ker_ne_top _ h
  exact Set.not_subset.mp ne

theorem tangent [IsDomain A] [IsNoetherianRing A] [CharZero F] [Module.Finite F L]
    [Algebra.FormallySmooth F A] (onto : Function.Surjective x) (hne : ¬ Function.Injective x) :
    Nonempty (Tangent x) := by
  obtain ⟨a,ha,ha'⟩ := cotangent_element x hne
  let I := RingHom.ker x.toRingHom
  let D := A ⧸ I ^ 2
  let q : A →ₐ[F] D := Ideal.Quotient.mkₐ F _
  haveI := Algebra.FormallyEtale.of_isSeparable F L
  obtain ⟨s,hs⟩ := (Algebra.FormallySmooth.iff_split_surjection x onto).mp inferInstance
  letI : Algebra L D := s.toAlgebra
  have hqa : q a ≠ 0 := fun h => ha' (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one L hqa
  let δ : A →+ D := q.toLinearMap.toAddMonoidHom - (s.comp x).toLinearMap.toAddMonoidHom
  have delta (b) : δ b = q b - s (x b) := rfl
  have mem (b) : δ b ∈ I.cotangentIdeal := by
    rw [show I.cotangentIdeal = _ from (AlgHom.ker_kerSquareLift x).symm]
    change x.kerSquareLift (δ b) = 0
    rw [delta,map_sub,show x.kerSquareLift (q b) = x b from rfl,
      show x.kerSquareLift (s (x b)) = x b from DFunLike.congr_fun hs _,sub_self]
  refine ⟨⟨l.toAddMonoidHom.comp δ, ?_, ?_, a, ha, ?_⟩⟩
  · intro b
    change l (δ _) = _
    rw [delta,q.commutes,x.commutes,s.commutes,sub_self,map_zero]
  · intro b c
    have zero : δ b * δ c = 0 := by
      apply Ideal.mem_bot.mp
      rw [← I.cotangentIdeal_square, sq I.cotangentIdeal]
      exact Ideal.mul_mem_mul (mem b) (mem c)
    have prod : δ (b * c) = x b • δ c + x c • δ b := by
      rw [delta, map_mul, map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
      change _ = s (x b) * δ c + s (x c) * δ b
      simp only [delta] at zero ⊢
      linear_combination zero
    change l (δ (b*c)) = x b * l (δ c) + x c * l (δ b)
    rw [prod,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  · change l (δ a) = 1
    rw [delta,ha,map_zero,sub_zero,hl]

end
end ConjectureE.Disc
