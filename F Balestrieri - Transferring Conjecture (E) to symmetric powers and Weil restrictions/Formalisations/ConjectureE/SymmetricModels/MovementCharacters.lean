import ConjectureE.Core.Completion
import Mathlib.Algebra.Module.CharacterModule

/-! # Characters separate classes modulo every positive integer -/

namespace ConjectureE.GeometricModels.Movement
noncomputable section

variable {M : Type*} [AddCommGroup M] {n : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The order-n subgroup of the rational circle detects a character of
any abelian group of exponent dividing n. -/
theorem lift_character (hn : 0 < n) (c : M →+ AddCircle (1 : ℚ))
    (hc : ∀ x, n • c x = 0) :
    ∃ (j : ZMod n →+ AddCircle (1 : ℚ)) (f : M →+ ZMod n), ∀ x, j (f x) = c x := by
  let a : AddCircle (1 : ℚ) := ↑((1 : ℚ)/n)
  have ha : addOrderOf a = n := AddCircle.addOrderOf_period_div hn
  let g : ℤ →+ AddCircle (1 : ℚ) := (LinearMap.toSpanSingleton ℤ _ a).toAddMonoidHom
  have hg (m : ℤ) : g m = m • a := rfl
  have z : g n = 0 := by
    rw [hg,← addOrderOf_dvd_iff_zsmul_eq_zero,ha]
  let j := ZMod.lift n ⟨g,z⟩
  have hj : Function.Injective j := by
    apply (ZMod.lift_injective (n := n)).mpr
    intro m hm
    change g m = 0 at hm
    rwa [hg,← addOrderOf_dvd_iff_zsmul_eq_zero,ha,← ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
  have ex (x : M) : ∃ u, j u = c x := by
    obtain ⟨m,_,hm⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp (hc x)
    refine ⟨((m : ℤ) : ZMod n),?_⟩
    rw [show j (m : ℤ) = g m from ZMod.lift_coe n ⟨g,z⟩ m,hg,natCast_zsmul,← hm]
    exact (AddCircle.natCast_div_mul_eq_nsmul (1 : ℚ) n 1 m).symm
  choose t ht using ex
  exact ⟨j,⟨⟨t,hj ((ht 0).trans (c.map_zero.trans j.map_zero.symm))⟩,
    fun x y => hj (by rw [ht,map_add,map_add,ht,ht])⟩,ht⟩

theorem eq_mod (hn : 0 < n) {x y : M} (h : ∀ f : M →+ ZMod n, f x = f y) :
    ModN.mkQ n x = ModN.mkQ n y := by
  apply sub_eq_zero.mp
  apply CharacterModule.eq_zero_of_character_apply
  intro χ
  let c : M →+ AddCircle (1 : ℚ) := (show ModN M n →+ AddCircle (1 : ℚ) from χ).comp (ModN.mkQ n)
  have hc (z : M) : n • c z = 0 := by
    have hz : n • ModN.mkQ n z = 0 := by
      rw [← map_nsmul,← map_zero (ModN.mkQ n)]
      exact (mkQ_eq_iff _ _ _).mpr ⟨z,sub_zero _⟩
    change n • χ (ModN.mkQ n z) = 0
    rw [← map_nsmul,hz,map_zero]
  obtain ⟨j,f,hf⟩ := lift_character hn c hc
  rw [map_sub]
  exact sub_eq_zero.mpr ((hf x).symm.trans ((congrArg j (h f)).trans (hf y)))

end
end ConjectureE.GeometricModels.Movement
