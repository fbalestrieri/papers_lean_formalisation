import ConjectureE.Tsen.NonzeroSolutions

/-! # Endomorphisms commuting with a projective semilinear action -/

open Module
namespace ConjectureE.Tsen
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {F L V : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup V] [Module L V]

/-- A projective semilinear action with specified factor set. -/
structure Action (V : Type) [AddCommGroup V] [Module L V]
    (c : Gal(L/F) → Gal(L/F) → Lˣ) where
  act : Gal(L/F) → V ≃+ V
  scalar : ∀ (g : Gal(L/F)) (a : L) (v : V), act g (a • v) = g a • act g v
  mul : ∀ g h v, act g (act h v) = (c g h : L) • act (g * h) v

namespace Action
variable {c : Gal(L/F) → Gal(L/F) → Lˣ} (A : Action V c)

def Fixed (T : Module.End L V) : Prop := ∀ g v, T (A.act g v) = A.act g (T v)

def conj (g : Gal(L/F)) (T : Module.End L V) : Module.End L V where
  toFun x := A.act g (T ((A.act g).symm x))
  map_add' x y := by simp
  map_smul' a x := by
    have e : (A.act g).symm (a • x) = g.symm a • (A.act g).symm x := by
      apply (A.act g).injective
      rw [A.scalar,g.apply_symm_apply,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
    rw [e,map_smul,A.scalar,g.apply_symm_apply]
    rfl

theorem conj_act (g : Gal(L/F)) (T : Module.End L V) (x : V) :
    A.conj g T (A.act g x) = A.act g (T x) := by
  change A.act g (T ((A.act g).symm (A.act g x))) = _
  rw [AddEquiv.symm_apply_apply]

theorem conj_mul (g h : Gal(L/F)) (T : Module.End L V) :
    A.conj g (A.conj h T) = A.conj (g * h) T := by
  ext x
  obtain ⟨v,rfl⟩ := (A.act (g * h)).surjective x
  apply smul_right_injective V (Units.ne_zero (c g h))
  dsimp only
  rw [← map_smul,← A.mul,A.conj_act,A.conj_act,A.mul,A.conj_act]

theorem conj_one (T : Module.End L V) : A.conj 1 T = T := by
  have he : A.conj 1 (A.conj 1 T) = A.conj 1 T := by rw [A.conj_mul,one_mul]
  ext x
  apply (A.act 1).injective
  rw [← A.conj_act,he,A.conj_act]

theorem conj_smul (g : Gal(L/F)) (a : L) (T : Module.End L V) :
    A.conj g (a • T) = g a • A.conj g T := by
  ext x
  obtain ⟨v,rfl⟩ := (A.act g).surjective x
  rw [A.conj_act,LinearMap.smul_apply,LinearMap.smul_apply,A.conj_act,A.scalar]

variable [FiniteDimensional F L]

theorem trace_fixed (T : Module.End L V) : A.Fixed (∑ g, A.conj g T) := by
  intro g x
  rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft g).symm
  intro h
  obtain ⟨t,rfl⟩ := (Equiv.mulLeft g).surjective h
  rw [Equiv.symm_apply_apply]
  change A.conj (g * t) T (A.act g x) = _
  rw [← A.conj_mul,A.conj_act]

/-- The projective factors disappear under conjugation. Independence
of field embeddings makes the traces span the full endomorphism space. -/
theorem span_fixed : Submodule.span L {T | A.Fixed T} = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f,hf,hs⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  apply hf
  ext T
  let d (g : Gal(L/F)) := f (A.conj g T)
  have he : ∑ g : Gal(L/F), d g • g.toAlgHom.toLinearMap = 0 := by
    ext x
    have h := hs (Submodule.subset_span (show A.Fixed _ from A.trace_fixed (x • T)))
    rw [LinearMap.mem_ker,map_sum] at h
    simp only [A.conj_smul,map_smul,smul_eq_mul] at h
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,
      AlgEquiv.coe_algHom,LinearMap.zero_apply,smul_eq_mul,d]
    simpa only [mul_comm] using h
  have hind := (linearIndependent_algHom_toLinearMap F L L).comp _
    (AlgEquiv.coe_algHom_injective (R := F) (A₁ := L) (A₂ := L))
  have hz := linearIndependent_iff'.mp hind _ d he 1 (Finset.mem_univ _)
  simpa only [d,A.conj_one,LinearMap.zero_apply] using hz

end Action

end
end ConjectureE.Tsen
