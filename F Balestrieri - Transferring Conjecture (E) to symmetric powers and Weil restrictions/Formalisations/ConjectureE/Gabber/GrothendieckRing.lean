import ConjectureE.Gabber.ProjectiveClasses

/-! # Tensor product on the Grothendieck group -/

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

variable {G : Type*} [AddCommGroup G]

/-- The extension of an isomorphism-invariant additive function. -/
def extend (f : FinProj R → G) (he : ∀ A B : FinProj R, (A ≃ₗ[R] B) → f A = f B)
    (ha : ∀ A B, f (A.sum B) = f A + f B) : KZero R →+ G :=
  Algebra.GrothendieckAddGroup.lift
    { toFun := Quotient.lift f (fun A B (h : FinProj.iso A B) => h.elim (he A B))
      map_add' := fun a b => Quotient.inductionOn₂ a b ha
      map_zero' := by
        let O := pack R (Fin 0 → R)
        have h := (ha O O).symm.trans (he _ O (LinearEquiv.prodUnique (R := R)
          (M := Fin 0 → R) (M₂ := Fin 0 → R)))
        exact add_left_cancel (h.trans (add_zero _).symm) }

theorem lift_of (f : IsoClass R →+ G) (A : FinProj R) :
    Algebra.GrothendieckAddGroup.lift f (cl A) = f (IsoClass.of A) :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f) _

theorem extend_cl (f : FinProj R → G) (he ha) (A : FinProj R) : extend f he ha (cl A) = f A :=
  by unfold extend; rw [lift_of]; rfl

theorem hom_ext {f g : KZero R →+ G} (h : ∀ A, f (cl A) = g (cl A)) : f = g := by
  ext x
  obtain ⟨A,B,rfl⟩ := is_difference x
  rw [map_sub,map_sub,h,h]

def left (A : FinProj R) : KZero R →+ KZero R :=
  extend (fun B => cl (A.tensor B))
    (fun B C e => congr (A := A.tensor B) (B := A.tensor C) (TensorProduct.congr (LinearEquiv.refl R A) e))
    (fun B C => (congr (A := A.tensor (B.sum C)) (B := (A.tensor B).sum (A.tensor C))
      (TensorProduct.prodRight R R A B C)).trans (cl_sum _ _))

theorem left_cl (A B : FinProj R) : left A (cl B) = cl (A.tensor B) :=
  extend_cl _ _ _ _

def product : KZero R →+ KZero R →+ KZero R :=
  extend left
    (fun A B e => hom_ext fun C => by
      rw [left_cl,left_cl]
      exact congr (TensorProduct.congr e (.refl R C)))
    (fun A B => hom_ext fun C => by
      rw [AddMonoidHom.add_apply,left_cl,left_cl,left_cl,← cl_sum]
      exact congr (TensorProduct.prodLeft R R A B C))

instance : Mul (KZero R) := ⟨fun x y => product x y⟩
instance : One (KZero R) := ⟨cl (pack R R)⟩

theorem cl_tensor (A B : FinProj R) : cl (A.tensor B) = cl A * cl B := by
  change _ = product (cl A) (cl B)
  rw [product,extend_cl,left_cl]

theorem induct {p : KZero R → Prop} (x : KZero R)
    (base : ∀ A, p (cl A)) (step : ∀ a b, p a → p b → p (a-b)) : p x := by
  obtain ⟨A,B,rfl⟩ := is_difference x
  exact step _ _ (base A) (base B)

theorem sub_left (a b c : KZero R) : (a-b)*c = a*c-b*c :=
  DFunLike.congr_fun (map_sub product a b) c

theorem sub_right (a b c : KZero R) : a*(b-c) = a*b-a*c := map_sub (product a) b c

theorem commute (a b : KZero R) : a * b = b * a := by
  induction a using induct with
  | step a b ha hb => rw [sub_left,sub_right,ha,hb]
  | base A =>
    induction b using induct with
    | step a b ha hb => rw [sub_left,sub_right,ha,hb]
    | base B =>
      rw [← cl_tensor,← cl_tensor]
      exact congr (TensorProduct.comm R A B)

theorem assoc (a b c : KZero R) : a * b * c = a * (b * c) := by
  induction a using induct with
  | step a b ha hb => rw [sub_left,sub_left,sub_left,ha,hb]
  | base A =>
    induction b using induct with
    | step a b ha hb => rw [sub_right,sub_left,sub_left,sub_right,ha,hb]
    | base B =>
      induction c using induct with
      | step a b ha hb => rw [sub_right,sub_right,sub_right,ha,hb]
      | base C =>
        simp only [← cl_tensor]
        exact congr (TensorProduct.assoc R A B C)

theorem unit (x : KZero R) : 1 * x = x := by
  induction x using induct with
  | step a b ha hb => rw [sub_right,ha,hb]
  | base A =>
    change cl (pack R R) * cl A = _
    rw [← cl_tensor]
    exact congr (TensorProduct.lid R A)

instance : CommRing (KZero R) where
  mul_assoc := assoc
  mul_comm := commute
  one_mul := unit
  mul_one x := (commute _ _).trans (unit x)
  left_distrib x := map_add (product x)
  right_distrib x y z := DFunLike.congr_fun (map_add product x y) z
  mul_zero x := map_zero (product x)
  zero_mul x := (commute _ _).trans (map_zero (product x))

end KZero

end
end ConjectureE.Gabber
