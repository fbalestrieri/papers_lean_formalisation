import ConjectureE.EtaleFibre.IntegralPoints
import ConjectureE.EtaleFibre.RationalSections

/-! # Constructing paths from a geometric generic point -/

open CategoryTheory
open scoped TensorProduct
namespace ConjectureE.EtaleFibre
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {A S Ω E : Type} [CommRing A] [CommRing S] [Algebra A S] [Field Ω] [Field E]
    [Algebra A Ω] [Algebra A E]

/-- Over an integral source, two lifts to a finite étale scheme
agree everywhere if they agree at one geometric point. -/
theorem separated [IsDomain S] (C : Cover A) (f : S →ₐ[A] E)
    {x y : C.B →ₐ[A] S} (h : f.comp x = f.comp y) : x = y := by
  obtain ⟨t,ht,prod⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.mp
    (inferInstance : Algebra.FormallyUnramified A C.B)
  let j := Algebra.TensorProduct.productMap x y
  have H (a : C.B ⊗[A] C.B) :
      f (j a) = f (x (Algebra.TensorProduct.lmul' A a)) := by
    induction a with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b =>
      have e : f (x b) = f (y b) := DFunLike.congr_fun h b
      simp [j,e]
  have ne : j t ≠ 0 := by
    intro he
    have e := H t
    rw [he,prod,map_zero,map_one,map_one] at e
    exact zero_ne_one e
  ext a
  have he := congrArg j (ht a)
  rw [map_mul,map_zero] at he
  have eq := (mul_eq_zero.mp he).resolve_right ne
  symm
  simpa [j,sub_eq_zero] using eq

def integralPoint (C : Cover A) (x : Points C Ω) : C.B →ₐ[A] integralClosure A Ω :=
  x.codRestrict _ (fun b => (Algebra.IsIntegral.isIntegral (R := A) b).map x)

def reducePoint (φ : integralClosure A Ω →ₐ[A] E) (C : Cover A) (x : Points C Ω) :
    Points C E := φ.comp (integralPoint C x)

theorem reduce_injective (φ : integralClosure A Ω →ₐ[A] E) (C : Cover A) :
    Function.Injective (reducePoint φ C) := by
  intro x y he
  have eq := separated C φ (x := integralPoint C x) (y := integralPoint C y) he
  exact AlgHom.ext fun a => congrArg Subtype.val (DFunLike.congr_fun eq a)

/-- Going down after base change to the integral closure puts every
special point below a generic point, for the chosen extension φ. -/
theorem reduce_surjective [IsAlgClosed Ω] (φ : integralClosure A Ω →ₐ[A] E) (C : Cover A) :
    Function.Surjective (reducePoint φ C) := by
  intro y
  let R := integralClosure A Ω
  let j := Algebra.TensorProduct.productMap φ y
  obtain ⟨g,hg⟩ := generic_below (A := R) (Ω := Ω)
    (show Function.Injective (algebraMap R Ω) from Subtype.val_injective) j.toRingHom
  let x : Points C Ω := (g.restrictScalars A).comp Algebra.TensorProduct.includeRight
  refine ⟨x,AlgHom.ext fun a => ?_⟩
  let v : R := integralPoint C x a
  have e : g ((1 : R) ⊗ₜ[A] a - algebraMap R _ v) = 0 := by
    rw [map_sub,AlgHom.commutes,sub_eq_zero]
    rfl
  have h : j ((1 : R) ⊗ₜ[A] a - v ⊗ₜ[A] 1) = 0 := hg _ e
  change φ v = y a
  symm
  simpa [j,sub_eq_zero] using h

def pathOfReduction [IsAlgClosed Ω] (φ : integralClosure A Ω →ₐ[A] E) :
    fibreFunctor A Ω ≅ fibreFunctor A E :=
  NatIso.ofComponents (fun C => FintypeCat.equivEquivIso (Equiv.ofBijective
      (reducePoint φ C) ⟨reduce_injective φ C,reduce_surjective φ C⟩))
    (fun _ => FintypeCat.hom_ext _ _ fun _ => rfl)

theorem path_exists [IsAlgClosed Ω] [IsAlgClosed E]
    (inj : Function.Injective (algebraMap A Ω)) :
    Nonempty (fibreFunctor A Ω ≅ fibreFunctor A E) := by
  have hi : Function.Injective (algebraMap A (integralClosure A Ω)) :=
    fun _ _ h => inj (congrArg Subtype.val h)
  obtain ⟨φ⟩ := extend_integral (E := E) hi
  exact ⟨pathOfReduction φ⟩

theorem rational_path [IsAlgClosed Ω] (inj : Function.Injective (algebraMap A Ω))
    (q : A →+* ℚ) : Nonempty (RationalPath Ω q) := by
  letI := residueAlgebra q
  exact path_exists inj

end
end ConjectureE.EtaleFibre
