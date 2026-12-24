import ConjectureE.Gabber.SignedTensor

/-! # Nilpotence of virtual projective modules of rank zero -/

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

namespace KZero

/-- Scalars giving a two-term factorisation for some power of a fixed
class. The tensor differential adds the scalars and multiplies the classes. -/
def factorIdeal (x : KZero R) : Ideal R where
  carrier := {a | ∃ (n : ℕ) (A B : FinProj R), Factors A B a ∧ cl A - cl B = x^n}
  zero_mem' := by
    obtain ⟨A,B,h⟩ := is_difference x
    exact ⟨1,A,B,⟨0,0,by simp,by simp⟩,by rw [pow_one,h]⟩
  add_mem' := by
    rintro a b ⟨n,A,B,ha,he⟩ ⟨m,C,D,hb,hf⟩
    refine ⟨n+m,_,_,ha.tensor hb,?_⟩
    rw [pow_add,← he,← hf,cl_sum,cl_sum,cl_tensor,cl_tensor,cl_tensor,cl_tensor,
      sub_mul,mul_sub,mul_sub]
    abel
  smul_mem' := by
    rintro c a ⟨n,A,B,h,e⟩
    exact ⟨n,A,B,h.scale c,e⟩

theorem nilpotent {x : KZero R} (h : ∀ p : PrimeSpectrum R, rank p x = 0) : IsNilpotent x := by
  obtain ⟨A,B,rfl⟩ := is_difference x
  have he : factorIdeal (cl A - cl B) = ⊤ := by
    by_contra ht
    obtain ⟨p,hp,hi⟩ := Ideal.exists_le_maximal _ ht
    have H := h ⟨p,inferInstance⟩
    rw [map_sub,rank_cl,rank_cl,sub_eq_zero,Int.ofNat_inj] at H
    obtain ⟨a,ha,hs⟩ := factor_at_prime A B _ H
    exact ha (hi ⟨1,A,B,hs,(pow_one _).symm⟩)
  have ho : (1 : R) ∈ factorIdeal (cl A - cl B) := by rw [he]; trivial
  obtain ⟨n,C,D,hc,hD⟩ := ho
  exact ⟨n,hD.symm.trans (sub_eq_zero.mpr hc.unit)⟩

end KZero

end
end ConjectureE.Gabber
