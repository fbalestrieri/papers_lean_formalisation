import ConjectureE.FinitePlaces.FiniteTensor

/-! # Transport of finite places under field automorphisms -/

open NumberField IsDedekindDomain
open scoped TensorProduct
namespace ConjectureE.FinitePlaces
noncomputable section

set_option maxHeartbeats 550000

variable {K E : Type} [Field K] [Field E] [NumberField E] [Algebra K E]

variable (g : Gal(E/K)) (w : FinitePlace E)

abbrev throughAut := (algebraMap E (Completion w)).comp g.toAlgHom.toRingHom

theorem through_nontrivial : (place (throughAut g w)).IsNontrivial := by
  obtain ⟨x,hx,h⟩ := finite_nontrivial w
  refine ⟨g.symm x,(map_ne_zero_iff g.symm g.symm.injective).mpr hx,?_⟩
  change ‖algebraMap E (Completion w) (g (g.symm x))‖ ≠ 1
  rw [g.apply_symm_apply,norm_map]
  exact h

def shift : FinitePlace E :=
  FinitePlace.mk (inducedPrime (place (throughAut g w))
    (nonarchimedean _) (through_nontrivial g w))

theorem shift_equiv : (shift g w).val.IsEquiv (place (throughAut g w)) :=
  (induced_equiv _ _ (through_nontrivial g w)).symm

theorem shift_lt (x : E) : (shift g w).val x < 1 ↔ w.val (g x) < 1 := by
  rw [(shift_equiv g w).lt_one_iff]
  exact (norm_map w (g x)) ▸ Iff.rfl

theorem shift_one : shift (1 : Gal(E/K)) w = w :=
  unique_place (AbsoluteValue.isEquiv_iff_lt_one_iff.mpr (shift_lt 1 w))

theorem shift_mul (h : Gal(E/K)) : shift (g*h) w = shift h (shift g w) := by
  apply unique_place
  rw [AbsoluteValue.isEquiv_iff_lt_one_iff]
  intro x
  rw [shift_lt,shift_lt,shift_lt]
  rfl

theorem through_exists {v : FinitePlace E} (h : shift g w = v) :
    ∃ a : Completion v →+* Completion w, Continuous a ∧
      ∀ x, a (algebraMap E (Completion v) x) = algebraMap E (Completion w) (g x) := by
  subst v
  exact ⟨extend _ _ (shift_equiv g w),continuous_extend _ _ _,extend_map _ _ _⟩

theorem through_iso {v : FinitePlace E} (h : shift g w = v) :
    ∃ a : Completion v →+* Completion w, Continuous a ∧ Function.Bijective a ∧
      ∀ x, a (algebraMap E (Completion v) x) = algebraMap E (Completion w) (g x) := by
  obtain ⟨a,ha,ea⟩ := through_exists g w h
  obtain ⟨b,hb,eb⟩ := through_exists g⁻¹ v (show shift g⁻¹ v = w by
    rw [← h,← shift_mul,mul_inv_cancel,shift_one])
  have e : (fun y => a (b y)) = id := by
    apply (w.maximalIdeal.denseRange_algebraMap E).equalizer (ha.comp hb) continuous_id
    funext x
    change a (b (algebraMap E (Completion w) x)) = algebraMap E (Completion w) x
    rw [eb,ea]
    exact congrArg (algebraMap E (Completion w)) (g.apply_symm_apply x)
  exact ⟨a,ha,⟨a.injective,fun y => ⟨b y,congrFun e y⟩⟩,ea⟩

end
end ConjectureE.FinitePlaces
