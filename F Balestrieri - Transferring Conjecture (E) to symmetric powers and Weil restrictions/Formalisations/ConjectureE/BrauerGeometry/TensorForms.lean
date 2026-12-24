import ConjectureE.BrauerGeometry.VeroneseFamily

/-! # Homogeneous polynomials from tensor coordinates -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

open scoped TensorProduct
open Twisted
variable {F H J : Twisted z ⊤ r} {m : ℕ}

namespace Veronese
variable {E : Twisted z ⊤ 1} {a b : Point z ⊤} {σ : a.R →+* S}

open MvPolynomial
variable (D : Coordinates E) (x : D.L.obj a) (e : Module.Basis (Fin (m+1)) a.R (E.obj a))

/-- The linear functional on a chosen basis with prescribed values in
a test algebra. -/
def evalBasis (σ : a.R →+* S) (v : Fin (m+1) → S) : E.obj a →ₛₗ[σ] S :=
  letI : Algebra a.R S := σ.toAlgebra
  let f := e.constr a.R v
  { toFun := f
    map_add' := map_add f
    map_smul' := by
      intro c y
      change f (c • y) = σ c * f y
      rw [map_smul, Algebra.smul_def]; rfl }

theorem evalBasis_eq (σ : a.R →+* S) (v : Fin (m+1) → S) (i : Fin (m+1)) :
    evalBasis e σ v (e i) = v i := by
  letI : Algebra a.R S := σ.toAlgebra
  exact e.constr_basis a.R v i

theorem evalBasis_uniq (v : E.obj a →ₛₗ[σ] S) :
    evalBasis e σ (fun i => v (e i)) = v := by
  apply e.ext
  exact evalBasis_eq e σ _

local notation "Poly" => MvPolynomial (Fin (m+1)) a.R

def universal : E.obj a →ₛₗ[(C : a.R →+* Poly)] Poly := evalBasis e C MvPolynomial.X

theorem universal_eq (i : Fin (m+1)) : universal e (e i) = MvPolynomial.X i :=
  evalBasis_eq e _ _ i

theorem universal_homogeneous (y : E.obj a) : IsHomogeneous (universal e y) 1 := by
  have h : y ∈ Submodule.span a.R (Set.range e) := by rw [e.span_eq]; trivial
  induction h using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i,rfl⟩ := ht
    rw [universal_eq]
    exact isHomogeneous_X _ _
  | zero => rw [map_zero]; exact isHomogeneous_zero _ _ _
  | add y w hy hw ih jh => rw [map_add]; exact ih.add jh
  | smul c y hy ih =>
    rw [map_smulₛₗ,smul_eq_mul]
    exact (isHomogeneous_C _ c).mul ih

theorem universal_power (l : ℕ) (y : (E.power l).obj a) :
    IsHomogeneous (powerEval (universal e) l y) l := by
  induction l with
  | zero => exact isHomogeneous_C (Fin (m+1)) (show a.R from y)
  | succ l ih =>
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact isHomogeneous_zero _ _ _
    | add y w h k => rw [map_add]; exact h.add k
    | tmul y t => rw [powerEval_tmul]; exact (ih y).mul (universal_homogeneous e t)

def forms (i : Fin (D.d+1)) : Poly := values D x (universal e) i

theorem forms_homogeneous (i : Fin (D.d+1)) : IsHomogeneous (forms D x e i) n :=
  universal_power e n _

theorem eval_universal (v : E.obj a →ₛₗ[σ] S) (y : E.obj a) :
    eval₂Hom σ (fun i => v (e i)) (universal e y) = v y := by
  have h : y ∈ Submodule.span a.R (Set.range e) := by rw [e.span_eq]; trivial
  induction h using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i,rfl⟩ := ht
    rw [universal_eq,eval₂Hom_X']
  | zero => simp
  | add y w hy hw ih jh => rw [map_add,map_add,ih,jh,map_add]
  | smul c y hy ih =>
    rw [map_smulₛₗ,smul_eq_mul,map_mul,eval₂Hom_C,ih,map_smulₛₗ,smul_eq_mul]

theorem eval_forms (v : E.obj a →ₛₗ[σ] S) (i : Fin (D.d+1)) :
    eval₂Hom σ (fun j => v (e j)) (forms D x e i) = values D x v i := by
  have h : (eval₂Hom σ (fun j => v (e j))).comp (C : a.R →+* Poly) = σ := by
    ext y
    exact eval₂Hom_C ..
  have H := values_change D x (universal e) v _ h 1
    (fun y => by rw [one_mul, eval_universal]) i
  rw [one_pow,one_mul] at H
  exact H.symm

theorem eval_forms_basis (σ : a.R →+* S) (v : Fin (m+1) → S) (i : Fin (D.d+1)) :
    eval₂Hom σ v (forms D x e i) = values D x (evalBasis e σ v) i := by
  simpa only [evalBasis_eq] using eval_forms D x e (evalBasis e σ v) i

variable {D x}

theorem Full.forms_mem (hx : Full D x) (t : (E.power n).obj a) :
    powerEval (universal e) n t ∈ Submodule.span a.R (Set.range (forms D x e)) := by
  have ht : t ∈ Submodule.span a.R (Set.range (fun i => (D.s i).app a x)) := by
    rw [show Submodule.span _ _ = ⊤ from hx]; trivial
  induction ht using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact Submodule.subset_span (Set.mem_range_self i)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y w hy hw ih jh => rw [map_add]; exact Submodule.add_mem _ ih jh
  | smul c y hy ih =>
    rw [map_smulₛₗ,smul_eq_mul,← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ c ih

theorem Full.mixed (hx : Full D x) (hn : 0 < n) (i j : Fin (m+1)) :
    MvPolynomial.X i ^ (n-1) * MvPolynomial.X j ∈
      Submodule.span a.R (Set.range (forms D x e)) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ hn)
  | succ l =>
    have h := hx.forms_mem e (repeatT (e i) l ⊗ₜ[a.R] e j)
    rw [powerEval_tmul, powerEval_repeat, universal_eq, universal_eq] at h
    exact h

/-- The projective equations associated to a common generator of the
line bundle give a system containing every mixed Veronese monomial. -/
theorem Full.family (hx : Full D x) (hn : 0 < n) :
    Param.Veronese.Family (forms D x e) n :=
  ⟨hn,forms_homogeneous D x e,hx.mixed e hn⟩

end Veronese
end Twist
end
end ConjectureE.Gabber
