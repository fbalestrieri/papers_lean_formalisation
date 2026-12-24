import ConjectureE.SheafLift.AdicInvariant

/-! # Restriction on the arithmetic Brauer groups of finite completions -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option synthInstance.maxHeartbeats 35000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance high] FinitePlaces.nontriviallyNormed
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

open NumberField IsDedekindDomain ClassFieldTheory FieldCohomology
open FinitePlaces renaming Completion → CompAt

variable (v : FinitePlace K) (w : FinitePlace E)
    [Algebra (CompAt v) (CompAt w)] [FiniteDimensional (CompAt v) (CompAt w)]

def invAt (v : FinitePlace K) : Brauer (space (CompAt v)) ≃+ AddCircle (1 : ℚ) :=
  (continuousEquiv _).trans (ClassFieldTheory.Brauer.finitePlaceBrauerInvariantEquiv K v.maximalIdeal)

theorem inv_restrict (hc : Continuous (algebraMap (CompAt v) (CompAt w)))
    (x : Brauer (space (CompAt v))) :
    invAt w (brauerPullback (spec (algebraMap (CompAt v) (CompAt w))) x) =
      Module.finrank (CompAt v) (CompAt w) • invAt v x := by
  letI := adicRel v
  letI := adicRel w
  letI := finitePlaceCompletionIsNonarchimedeanLocalField K v.maximalIdeal
  letI := finitePlaceCompletionIsNonarchimedeanLocalField E w.maximalIdeal
  letI := adic_extension v w hc
  simp only [invAt,AddEquiv.trans_apply,continuousEquiv_natural]
  rw [adic_invariant v,adic_invariant w,ClassFieldTheory.Brauer.localBrauerInvariant_restrict]

theorem circle_div {n : ℕ} (hn : n ≠ 0) (t : AddCircle (1 : ℚ)) :
    ∃ a : AddCircle (1 : ℚ), n • a = t := by
  obtain ⟨q,rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨↑(q / (n : ℚ)),?_⟩
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

theorem adic_surj (hc : Continuous (algebraMap (CompAt v) (CompAt w))) :
    Function.Surjective (brauerPullback (spec (algebraMap (CompAt v) (CompAt w)))) := by
  intro b
  let n := Module.finrank (CompAt v) (CompAt w)
  have hn : n ≠ 0 := (Module.finrank_pos).ne'
  obtain ⟨a,ha⟩ := circle_div hn (invAt w b)
  refine ⟨(invAt v).symm a,(invAt w).injective ?_⟩
  rw [inv_restrict v w hc,AddEquiv.apply_symm_apply]
  exact ha

theorem adic_kill (hc : Continuous (algebraMap (CompAt v) (CompAt w)))
    (x : Brauer (space (CompAt v))) (hx : Module.finrank (CompAt v) (CompAt w) • x = 0) :
    brauerPullback (spec (algebraMap (CompAt v) (CompAt w))) x = 0 := by
  apply (invAt w).injective
  rw [inv_restrict v w hc,← map_nsmul,hx,map_zero,map_zero]

theorem inv_iso (v : FinitePlace K) (w : FinitePlace E)
    (a : CompAt v →+* CompAt w) (hc : Continuous a) (ha : Function.Bijective a)
    (x : Brauer (space (CompAt v))) :
    invAt w (brauerPullback (spec a) x) = invAt v x := by
  letI : Algebra (CompAt v) (CompAt w) := a.toAlgebra
  haveI : Module.Finite (CompAt v) (CompAt w) := Module.Finite.of_surjective
    (Algebra.linearMap _ _) ha.surjective
  have he : Function.Bijective (algebraMap (CompAt v) (CompAt w)) := ha
  have h := inv_restrict v w hc x
  rw [Module.finrank_of_bijective_algebraMap he,one_smul] at h
  exact h

end
end ConjectureE.SheafLift.Third
