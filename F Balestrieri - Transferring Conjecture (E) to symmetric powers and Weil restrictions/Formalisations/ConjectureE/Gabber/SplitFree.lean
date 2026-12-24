import ConjectureE.Gabber.FreeCancellation

/-! # Extracting free summands while preserving projectivity -/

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

def split_ker (f : M →ₗ[R] N) (g : N →ₗ[R] M) (h : ∀ z, f (g z) = z) :
    (LinearMap.ker f × N) ≃ₗ[R] M :=
  { (LinearMap.ker f).subtype.coprod g with
    invFun := fun x => (⟨x - g (f x),LinearMap.mem_ker.mpr (by rw [map_sub,h,sub_self])⟩,f x)
    left_inv := by
      intro x
      obtain ⟨⟨m,hm⟩,n⟩ := x
      change f m = 0 at hm
      apply Prod.ext
      · apply Subtype.ext
        change m + g n - g (f (m + g n)) = m
        rw [map_add,hm,h,zero_add,add_sub_cancel_right]
      · change f (m + g n) = n
        rw [map_add,hm,h,zero_add]
    right_inv := fun _ => sub_add_cancel _ _ }

theorem finite_projective_left [Module.Finite R M] [Projective R M]
    (e : (N × P) ≃ₗ[R] M) : Module.Finite R N ∧ Projective R N := by
  let f := (LinearMap.fst R N P).comp e.symm.toLinearMap
  let g := e.toLinearMap.comp (LinearMap.inl R N P)
  have he : f.comp g = LinearMap.id := by
    ext x
    simp [f,g]
  exact ⟨Module.Finite.of_surjective f (fun x => ⟨g x,LinearMap.congr_fun he x⟩),
    Projective.of_split g f he⟩

theorem finite_complement (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Projective R M] :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module R N), Module.Finite R N ∧ Projective R N ∧
      Free R (M × N) := by
  obtain ⟨m,f,g,_,_,h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let e := split_ker f g (LinearMap.congr_fun h)
  obtain ⟨hf,hp⟩ := finite_projective_left e
  exact ⟨_,_,_,hf,hp,Free.of_equiv (e.symm.trans (LinearEquiv.prodComm _ _ _))⟩

theorem Generated.split_free [Algebra k R] [Infinite k] (h : Generated k R d)
    [Module.Finite R M] [Projective R M] (n : ℕ)
    (hr : ∀ p : PrimeSpectrum R, d + n ≤ rankAtStalk M p) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module R N), Module.Finite R N ∧ Projective R N ∧
      Nonempty ((N × (Fin n → R)) ≃ₗ[R] M) := by
  induction n generalizing M with
  | zero => exact ⟨M,_,_,inferInstance,inferInstance,⟨LinearEquiv.prodUnique⟩⟩
  | succ n ih =>
    obtain ⟨z,l,hl⟩ := h.summand (M := M) (fun p => by have := hr p; omega)
    let e := split_ker l (LinearMap.toSpanSingleton R M z)
      (fun r => by simp [hl])
    obtain ⟨hf,hp⟩ := finite_projective_left e
    have H (p : PrimeSpectrum R) : d + n ≤ rankAtStalk (LinearMap.ker l) p := by
      have := hr p
      haveI hn : Nontrivial R := p.nontrivial
      rw [← rankAtStalk_eq_of_equiv e,rankAtStalk_prod,Pi.add_apply,rankAtStalk_eq_finrank_of_free
        (M := R),Module.finrank_self] at this
      change d + (n+1) ≤ _ + 1 at this
      omega
    obtain ⟨N,_,_,hN,hP,⟨u⟩⟩ := ih H
    exact ⟨N,_,_,hN,hP,⟨(split_last R N n).trans
      ((u.prodCongr (LinearEquiv.refl R R)).trans e)⟩⟩

end
end ConjectureE.Gabber
