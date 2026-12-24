import ConjectureE.Gabber.PowerNormalisation

/-! # A uniform exponent for a finitely generated image -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι J : Type}

open scoped TensorProduct
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {d r m n : ℕ}

theorem power_kills [Module.Finite R M] [Module.Finite R P] (f : M →ₗ[R] N) (s : P →ₗ[R] R)
    (h : ∀ t x, ∃ i : ℕ, (s t)^i • f x = 0) :
    ∃ i : ℕ, (LinearMap.range s)^i ≤ (LinearMap.range f).annihilator := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (Submodule.fg_range s)
  rintro _ ⟨t,rfl⟩
  obtain ⟨m,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  choose i hi using fun j => h t (v j)
  let d := Finset.univ.sup i
  refine ⟨d,Submodule.mem_annihilator.mpr ?_⟩
  rintro _ ⟨x,rfl⟩
  have hx : x ∈ Submodule.span R (Set.range v) := by rw [hv]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    have he : i j ≤ d := Finset.le_sup (Finset.mem_univ _)
    rw [← Nat.sub_add_cancel he,pow_add,mul_smul,hi,smul_zero]
  | zero => rw [map_zero,smul_zero]
  | add x y _ _ hx hy => rw [map_add,smul_add,hx,hy,zero_add]
  | smul a x _ hx => rw [map_smul,smul_comm,hx,smul_zero]

end
end ConjectureE.Gabber
