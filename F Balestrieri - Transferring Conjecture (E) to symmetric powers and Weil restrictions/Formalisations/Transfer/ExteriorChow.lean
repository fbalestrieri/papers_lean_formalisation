import Transfer.ExteriorCycles

/-! # The integral exterior product on the Chow quotient -/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.ZeroCycles (imagePoint)
open FreeAbelianGroup (coeff)
open Function (update)
noncomputable section

namespace ConjectureE.Transfer.Weil.SchemeProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type} [Fintype I]

/-- Replace all entries by replacing the entries one by one. -/
theorem replace_entries [DecidableEq I] {A : I → Type*} {B : Type*}
    (f : (∀ i, A i) → B) (x y : ∀ i, A i)
    (h : ∀ i m, f (update m i (x i)) = f (update m i (y i))) : f x = f y := by
  let z (s : Finset I) := fun i => if i ∈ s then y i else x i
  have H (s : Finset I) : f x = f (z s) := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | @insert i s hi ih =>
      have e : update (z s) i (x i) = z s := by
        simp [z,hi]
      have e' : update (z s) i (y i) = z (Insert.insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [z]
        rw [Function.update_of_ne hj]
        simp [z,hj]
      exact ih.trans (by simpa only [e,e'] using h i (z s))
  simpa [z] using H Finset.univ

variable {k : Type} [Field k] [CharZero k] {X : I → Scheme.{0}} {Y : Scheme.{0}}
    {p : ∀ i, X i ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    [∀ i, IsProper (p i)] [IsProper q] (D : SchemeProduct p q)
    (z : ∀ i, ZeroCycle (X i))

attribute [local instance] proj_proper other_proper

section
variable [DecidableEq I] (i : I)

theorem coeff_update (x : ClosedPoint Y) (v : ZeroCycle (X i)) :
    coeff x (D.exterior (update z i v)) =
      coeff (imagePoint (D.proj i).val x) v *
        ∏ j ∈ ({i} : Finset I)ᶜ, coeff (imagePoint (D.proj j).val x) (z j) := by
  rw [coeff_exterior,Fintype.prod_eq_mul_prod_compl i,Function.update_self]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (show j ≠ i by simpa using hj)]

/-- Fixing all other entries gives a homomorphism on cycles. -/
def along : ZeroCycle (X i) →+ ZeroCycle Y where
  toFun v := D.exterior (update z i v)
  map_zero' := by
    apply (FreeAbelianGroup.equivFinsupp _).injective
    apply Finsupp.ext
    intro x
    change coeff x _ = coeff x 0
    rw [coeff_update,map_zero,zero_mul,map_zero]
  map_add' v w := by
    apply (FreeAbelianGroup.equivFinsupp _).injective
    apply Finsupp.ext
    intro x
    change coeff x _ = coeff x (_ + _)
    rw [map_add,coeff_update,coeff_update,coeff_update,map_add,add_mul]

/-- The slice calculation proves compatibility in a single entry. -/
theorem update_respects {v w : ZeroCycle (X i)} (h : CH0.mk (p i) v = CH0.mk (p i) w) :
    CH0.mk q (D.exterior (update z i v)) = CH0.mk q (D.exterior (update z i w)) := by
  letI := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨Z,r,hr,⟨E⟩⟩ := exists_proper (fun j : {j // j ≠ i} => p j.val)
  letI := hr
  have he (u : ZeroCycle (X i)) :
      D.exterior (update z i u) =
        Exterior.binary (D.split i E) u (E.exterior fun j => z j.val) := by
    rw [D.exterior_split _ i E,Function.update_self]
    have hn : (fun j : {j // j ≠ i} => update z i u j.val) = (fun j : {j // j ≠ i} => z j.val) :=
      funext fun j => Function.update_of_ne j.property _ _
    rw [hn]
  rw [he,he]
  exact Exterior.binary_respects (D.split i E) q (D.proj i).property h _

end

theorem exterior_respects (w : ∀ i, ZeroCycle (X i))
    (h : ∀ i, CH0.mk (p i) (z i) = CH0.mk (p i) (w i)) :
    CH0.mk q (D.exterior z) = CH0.mk q (D.exterior w) := by
  classical
  exact replace_entries (fun u => CH0.mk q (D.exterior u)) z w fun i m =>
    D.update_respects m i (h i)

/-- The exterior product on proper Chow groups. -/
def product (x : ∀ i, CH0 (p i)) : CH0 q :=
  CH0.mk q (D.exterior fun i => Classical.choose (CH0.mk_surjective (p i) (x i)))

theorem product_mk :
    D.product (fun i => CH0.mk (p i) (z i)) = CH0.mk q (D.exterior z) :=
  D.exterior_respects _ z fun i => Classical.choose_spec (CH0.mk_surjective (p i) _)

theorem product_update [DecidableEq I] (i : I) (v : ZeroCycle (X i)) :
    D.product (update (fun j => CH0.mk (p j) (z j)) i (CH0.mk (p i) v)) =
      CH0.mk q (D.along z i v) := by
  have h : update (fun j => CH0.mk (p j) (z j)) i (CH0.mk (p i) v) =
      fun j => CH0.mk (p j) (update z i v j) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    rw [Function.update_of_ne hj,Function.update_of_ne hj]
  rw [h,product_mk]
  rfl

/-- Integral multilinearity, including negative entries. -/
def multilinear : MultilinearMap ℤ (fun i => CH0 (p i)) (CH0 q) where
  toFun := D.product
  map_update_add' m i x y := by
    choose z hz using fun j => CH0.mk_surjective (p j) (m j)
    obtain ⟨v,rfl⟩ := CH0.mk_surjective (p i) x
    obtain ⟨w,rfl⟩ := CH0.mk_surjective (p i) y
    rw [← funext hz,← map_add,product_update,product_update,product_update,map_add,map_add]
  map_update_smul' m i c x := by
    choose z hz using fun j => CH0.mk_surjective (p j) (m j)
    obtain ⟨v,rfl⟩ := CH0.mk_surjective (p i) x
    rw [← funext hz,← map_zsmul,product_update,product_update,map_zsmul,map_zsmul]

/-- Congruences in all entries can be multiplied at the original modulus. -/
theorem product_congr (x y : ∀ i, CH0 (p i)) (n : ℕ)
    (h : ∀ i, ModN.mkQ n (x i) = ModN.mkQ n (y i)) :
    ModN.mkQ n (D.product x) = ModN.mkQ n (D.product y) := by
  classical
  refine replace_entries (fun u => ModN.mkQ n (D.product u)) x y fun i m => ?_
  exact congrArg (reduceMap (dvd_refl n) (D.multilinear.toLinearMap m i).toAddMonoidHom) (h i)

end ConjectureE.Transfer.Weil.SchemeProduct
