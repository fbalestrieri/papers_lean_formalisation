import ConjectureE.Gabber.GrothendieckRing

/-! # Ranks, sums and tensor powers in the Grothendieck ring -/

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

namespace FinProj

theorem copies_projective (A : FinProj R) (n : ℕ) : Projective R (Fin n → A) := by
  induction n with
  | zero =>
    haveI : Unique (Fin 0 → A) := inferInstance
    exact Projective.of_equiv (LinearEquiv.ofSubsingleton (R := R)
      (M := Fin 0 → R) (M₂ := Fin 0 → A))
  | succ n ih =>
    exact Projective.of_equiv (Fin.consLinearEquiv R (fun _ : Fin (n+1) => A))

def copies (A : FinProj R) (n : ℕ) : FinProj R := by
  letI := A.copies_projective n
  exact pack R (Fin n → A)

def power (A : FinProj R) : ℕ → FinProj R
  | 0 => pack R R
  | n+1 => (A.power n).tensor A

end FinProj

namespace KZero

theorem cl_copies (A : FinProj R) (n : ℕ) : cl (A.copies n) = n • cl A := by
  induction n with
  | zero =>
    rw [zero_smul]
    have h : cl (A.copies 0) + cl (A.copies 0) = cl (A.copies 0) := by
      rw [← cl_sum]
      exact congr (LinearEquiv.prodUnique (R := R) (M := Fin 0 → A) (M₂ := Fin 0 → A))
    exact add_left_cancel (h.trans (add_zero _).symm)
  | succ n ih =>
    rw [succ_nsmul,← ih,add_comm (cl _),← cl_sum]
    exact congr (Fin.consLinearEquiv R (fun _ : Fin (n+1) => A)).symm

theorem cl_power (A : FinProj R) (n : ℕ) : cl (A.power n) = cl A ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [FinProj.power,cl_tensor,ih,pow_succ]

theorem cl_free [Nontrivial R] (A : FinProj R) [Free R A] : cl A = (finrank R A : KZero R) := by
  rw [congr (A := A) (B := (pack R R).copies (finrank R A)) (finBasis R A).equivFun,
    cl_copies,nsmul_eq_mul,show cl (pack R R) = 1 from rfl,mul_one]

def size (p : PrimeSpectrum R) : KZero R →+ ℤ :=
  extend (fun A => (rankAtStalk A p : ℤ))
    (fun _ _ e => by dsimp only; rw [rankAtStalk_eq_of_equiv e])
    (fun A B => by
      change (rankAtStalk (A × B) p : ℤ) = _
      rw [rankAtStalk_prod,Pi.add_apply,Int.natCast_add])

theorem size_cl (p : PrimeSpectrum R) (A : FinProj R) : size p (cl A) = rankAtStalk A p :=
  extend_cl _ _ _ _

def rank (p : PrimeSpectrum R) : KZero R →+* ℤ :=
  { size p with
    map_one' := by
      haveI : Nontrivial R := p.nontrivial
      change size p (cl (pack R R)) = 1
      rw [size_cl]
      change (rankAtStalk R p : ℤ) = 1
      rw [rankAtStalk_eq_finrank_of_free,finrank_self]
      rfl
    map_mul' := by
      intro x y
      change size p (x * y) = size p x * size p y
      induction x using induct with
      | step a b ha hb => rw [sub_mul,map_sub,map_sub,sub_mul,ha,hb]
      | base A =>
        induction y using induct with
        | step a b ha hb => rw [mul_sub,map_sub,map_sub,mul_sub,ha,hb]
        | base B =>
          rw [← cl_tensor,size_cl,size_cl,size_cl]
          change (rankAtStalk (A ⊗[R] B) p : ℤ) = _
          rw [rankAtStalk_tensorProduct,Pi.mul_apply,Int.natCast_mul] }

theorem rank_cl (p : PrimeSpectrum R) (A : FinProj R) : rank p (cl A) = rankAtStalk A p :=
  size_cl p A

end KZero

end
end ConjectureE.Gabber
