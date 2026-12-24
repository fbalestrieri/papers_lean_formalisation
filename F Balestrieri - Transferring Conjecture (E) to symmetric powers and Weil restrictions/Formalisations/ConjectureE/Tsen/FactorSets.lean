import ConjectureE.Tsen.InvariantKernel

/-! # Splitting all Galois factor sets over a C₁ field -/

open Module
namespace ConjectureE.Tsen
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {F L V : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup V] [Module L V]
    {c : Gal(L/F) → Gal(L/F) → Lˣ}

def Split (c : Gal(L/F) → Gal(L/F) → Lˣ) : Prop :=
  ∃ a : Gal(L/F) → Lˣ, ∀ g h : Gal(L/F),
    g (a h : L) * (a g : L) = (c g h : L) * (a (g*h) : L)

namespace Action
variable (A : Action V c)

def restrict (W : Submodule L V) (hw : ∀ g v, v ∈ W → A.act g v ∈ W) :
    Action W c := by
  have inv (g : Gal(L/F)) (v : W) : (A.act g).symm v.val ∈ W := by
    have H := hw g⁻¹ _ v.property
    have he (x : V) : A.act 1 x = (c 1 1 : L) • x := by
      obtain ⟨y,rfl⟩ := (A.act 1).surjective x
      rw [A.mul,one_mul]
    rw [← (A.act g).apply_symm_apply v.val,A.mul,inv_mul_cancel,he] at H
    rw [W.smul_mem_iff (Units.ne_zero _),W.smul_mem_iff (Units.ne_zero _)] at H
    exact H
  exact {
    act := fun g => {
      toFun := fun v => ⟨A.act g v.val,hw g _ v.property⟩
      invFun := fun v => ⟨(A.act g).symm v.val,inv g v⟩
      left_inv := fun _ => Subtype.ext (AddEquiv.symm_apply_apply _ _)
      right_inv := fun _ => Subtype.ext (AddEquiv.apply_symm_apply _ _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    scalar := fun g a v => Subtype.ext (A.scalar g a v.val)
    mul := fun g h v => Subtype.ext (A.mul g h v.val) }

include A in
theorem split_of_one [Nontrivial V] (h : finrank L V = 1) : Split c := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have he := (finrank_eq_one_iff_of_nonzero v hv).mp h
  have aux (g : Gal(L/F)) : ∃ a : Lˣ, A.act g v = (a : L) • v := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
      (show A.act g v ∈ Submodule.span L {v} by rw [he]; trivial)
    have hne : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      exact hv ((A.act g).injective (ha.symm.trans (map_zero _).symm))
    exact ⟨Units.mk0 a hne,ha.symm⟩
  choose a ha using aux
  refine ⟨a,fun g t => ?_⟩
  have H := A.mul g t v
  rw [ha,A.scalar,ha,ha,smul_smul,smul_smul] at H
  exact smul_left_injective L hv H

variable [FiniteDimensional F L] [IsGalois F L]

theorem split (h : COne F) (n : ℕ) {W : Type} [AddCommGroup W] [Module L W]
    [FiniteDimensional L W] [Nontrivial W] (B : Action W c) (hn : finrank L W ≤ n) : Split c := by
  induction n generalizing W with
  | zero => exact (not_lt_of_ge hn finrank_pos).elim
  | succ n ih =>
    by_cases hw : 1 < finrank L W
    · obtain ⟨U,hu,hne,hU⟩ := B.smaller h hw
      haveI := Submodule.nontrivial_iff_ne_bot.mpr hu
      exact ih (B.restrict U hU) (Nat.le_of_lt_succ ((Submodule.finrank_lt hne).trans_le hn))
    have hp : 0 < finrank L W := finrank_pos
    exact B.split_of_one (by omega)

end Action

def Cocycle (c : Gal(L/F) → Gal(L/F) → Lˣ) : Prop :=
  ∀ g h t : Gal(L/F), g (c h t : L) * (c g (h * t) : L) = (c g h : L) * (c (g * h) t : L)

/-- The regular representation twisted by a multiplicative two-cocycle. -/
def regular (hc : Cocycle c) : Action (Gal(L/F) → L) c where
  act g := {
    toFun := fun v i => (c g (g⁻¹ * i) : L) * g (v (g⁻¹ * i))
    invFun := fun v i => g.symm ((c g i : L)⁻¹ * v (g*i))
    left_inv := fun v => by
      funext i
      dsimp only
      rw [inv_mul_cancel_left,inv_mul_cancel_left₀ (Units.ne_zero _),AlgEquiv.symm_apply_apply]
    right_inv := fun v => by
      funext i
      dsimp only
      rw [mul_inv_cancel_left,AlgEquiv.apply_symm_apply,mul_inv_cancel_left₀ (Units.ne_zero _)]
    map_add' := fun _ _ => by ext; simp [mul_add] }
  scalar g a v := by
    funext i
    simp [mul_left_comm]
  mul g h v := by
    funext i
    obtain ⟨t,rfl⟩ := (show ∃ t, g*h*t = i from (Equiv.mulLeft (g*h)).surjective i)
    change (c g (g⁻¹ * (g*h*t)) : L) * g ((c h _ : L) * h _) =
      (c g h : L) * ((c (g*h) _ : L) * (g*h) _)
    simp only [inv_mul_cancel_left]
    simp only [inv_mul_cancel_left,mul_assoc g h t,map_mul,AlgEquiv.mul_apply]
    rw [← mul_assoc]
    rw [mul_comm (c g (h*t) : L),hc g h t,mul_assoc]

theorem split_cocycle [FiniteDimensional F L] [IsGalois F L] (h : COne F) (hc : Cocycle c) :
    Split c := Action.split h _ (regular hc) le_rfl

end
end ConjectureE.Tsen
