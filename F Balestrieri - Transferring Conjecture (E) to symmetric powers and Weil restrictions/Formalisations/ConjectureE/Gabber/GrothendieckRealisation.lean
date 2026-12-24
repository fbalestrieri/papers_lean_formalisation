import ConjectureE.Gabber.GrothendieckRank

/-! # High-rank realisation and freeness of integral classes -/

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

theorem cl_standard (R : Type) [CommRing R] (n : ℕ) :
    cl ((pack R R).copies n) = (n : KZero R) := by
  rw [cl_copies,nsmul_eq_mul,show cl (pack R R) = 1 from rfl,mul_one]

theorem stably_free {A : FinProj R} (e : cl A = (n : KZero R)) : IsStablyFree R A := by
  rw [← cl_standard] at e
  obtain ⟨B,⟨u⟩⟩ := stable e
  obtain ⟨D,_,_,_,_,_⟩ := finite_complement R B
  let v : (A × (B × D)) ≃ₗ[R] ((Fin n → R) × (B × D)) :=
    (LinearEquiv.prodAssoc R A B D).symm.trans
      ((u.prodCongr (LinearEquiv.refl R D)).trans (.prodAssoc R _ B D))
  haveI := Free.of_equiv v.symm
  exact IsStablyFree.of_free_prod R A (B × D)

theorem shift [Nontrivial R] (x : KZero R) : ∃ (A : FinProj R) (n : ℕ), x + n = cl A := by
  obtain ⟨A,B,rfl⟩ := is_difference x
  obtain ⟨D,_,_,_,_,h⟩ := finite_complement R B
  let C := pack R D
  haveI : Free R (B.sum C) := h
  refine ⟨A.sum C,finrank R (B.sum C),?_⟩
  rw [← cl_free,cl_sum,cl_sum,← add_assoc,sub_add_cancel]

variable [Nontrivial R] [Algebra k R] [Infinite k]

theorem realise (h : Generated k R d) (x : KZero R)
    (hx : ∀ p : PrimeSpectrum R, (d : ℤ) ≤ rank p x) : ∃ A : FinProj R, cl A = x := by
  obtain ⟨A,n,e⟩ := shift x
  have hr (p : PrimeSpectrum R) : d + n ≤ rankAtStalk A p := by
    have H := congrArg (rank p) e
    rw [map_add,map_natCast,rank_cl] at H
    have := hx p
    omega
  obtain ⟨B,_,_,_,_,⟨u⟩⟩ := h.split_free n hr
  let C := pack R B
  have hc : cl (C.sum ((pack R R).copies n)) = cl A := congr u
  rw [cl_sum,cl_standard,← e] at hc
  exact ⟨C,add_right_cancel hc⟩

theorem free (h : Generated k R d) {A : FinProj R} (e : cl A = (n : KZero R)) (hn : d < n) :
    Free R A := by
  haveI := stably_free e
  apply h.free_of_stablyFree
  intro p
  have H := congrArg (rank p) e
  rw [rank_cl,map_natCast] at H
  omega

end KZero

end
end ConjectureE.Gabber
