import ConjectureE.SheafLift.ChartLifting

/-! # Galois descent on normalized affine charts -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal NormalOpen
open scoped TensorProduct nonZeroDivisors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R S F L : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Field F] [Algebra R F] [Field L] [Algebra R L] [Algebra F L] [IsScalarTower R F L]
    {r : R}

/-- The subgroup fixing the intermediate base. -/
def fixes (F : Type) [Field F] [Algebra R F] [Algebra F L] [IsScalarTower R F L]
    (m : S →ₐ[R] chart L r) : Subgroup Gal(L/F) where
  carrier := {g | ∀ x, g (m x).val = (m x).val}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro g h hg hh x
    rw [AlgEquiv.mul_apply,hh,hg]
  inv_mem' := by
    intro g hg x
    apply g.injective
    rw [← AlgEquiv.mul_apply,mul_inv_cancel,AlgEquiv.one_apply,hg]

variable [IsDomain R] [IsFractionRing R F] [FiniteDimensional F L] [IsGalois F L]

theorem chart_transitive (F : Type) [Field F] [Algebra R F] [IsFractionRing R F]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    {D : Type} [CommRing D] [IsDomain D] [Algebra R D] [Algebra.Etale R D]
    (a b : chart L r →ₐ[R] D) :
    ∃ g : Gal(L/F), a.comp (act r g) = b := by
  let E := FractionRing D
  haveI := chart_algebraic (F := F) L r
  haveI := algebraic (R := R) F L
  haveI := faithful (R := R) F L
  haveI := fractions L r
  have ex (p : chart L r →ₐ[R] D) :
      ∃ f : L →ₐ[R] E, ∀ x : chart L r, f x.val = algebraMap D E (p x) := by
    let j := (incl R D E).comp p
    have hj : Function.Injective j :=
      (IsFractionRing.injective D E).comp (injective_over p)
    exact ⟨IsFractionRing.liftAlgHom hj,fun x =>
      IsFractionRing.lift_algebraMap (K := L) (g := j.toRingHom) hj x⟩
  obtain ⟨f,hf⟩ := ex a
  obtain ⟨g,hg⟩ := ex b
  let u := f.comp (incl R F L)
  let v := g.comp (incl R F L)
  have he : v.toRingHom = u.toRingHom := IsLocalization.ringHom_ext R⁰
    (v.comp_algebraMap.trans u.comp_algebraMap.symm)
  letI : Algebra F E := u.toRingHom.toAlgebra
  let f' : L →ₐ[F] E := ⟨f.toRingHom,fun _ => rfl⟩
  let g' : L →ₐ[F] E := ⟨g.toRingHom,fun x => DFunLike.congr_fun he x⟩
  obtain ⟨σ,hσ⟩ := normal_embeddings f' g'
  refine ⟨σ,AlgHom.ext (fun x => (IsFractionRing.injective D E) ?_)⟩
  exact (hf (act r σ x)).symm.trans ((hσ x.val).trans (hg x))

variable [Algebra.Etale R S] [Algebra.Etale R (chart L r)]

theorem chart_torsor {k : Type} [Field k] (p : space R ⟶ space k) [Smooth p]
    (m : S →ₐ[R] chart L r) (hs : Function.Surjective (PrimeSpectrum.comap m.toRingHom)) :
    Torsor (arrow m) (fun g : fixes F m => onChart r g.val) := by
  haveI : Surjective (arrow m).left := ⟨hs⟩
  haveI := chart_algebraic (F := F) L r
  apply torsor_of_action p _ (fun g : fixes F m => act r g.val)
    (act_one _) (fun g h => act_mul _ _ _)
  · intro g
    rw [arrow_comp,show (act r g.val).comp m = m from AlgHom.ext
      (fun x => Subtype.ext (g.property x))]
  · exact (act_injective r).comp Subtype.val_injective
  intro D _ _ _ _ a b e
  obtain ⟨g,hg⟩ := chart_transitive F a b
  rw [arrow_comp,arrow_comp,← hg] at e
  have hey := arrow_injective e
  have h : g ∈ fixes F m := fun x => congrArg Subtype.val
    (injective_over a (DFunLike.congr_fun hey.symm x))
  exact ⟨⟨g,h⟩,hg⟩

end
end ConjectureE.SheafLift
