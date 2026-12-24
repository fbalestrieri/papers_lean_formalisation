import Transfer.BrauerSplitting
import ConjectureE.SheafLift.InvariantLift
import ConjectureE.Adic.AdicClosure

/-! # Descent of Kummer classes modulo constants along a disjoint extension -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer
open SheafLift SheafLift.Third SheafLift.RootTrace Infinitesimal
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {k L : Type} [Field k] [Field L] [Algebra k L] {X : Scheme.{0}} (p : X ⟶ space k) {n : ℕ}

open Brauer

/-- Restriction on Brauer groups modulo the image of the ground field. -/
def restrictModulo (L : Type) [Field L] [Algebra k L] :
    ModuloConstants p →+ ModuloConstants (extensionStructure L p) :=
  QuotientAddGroup.map (Br₀ p) (Br₀ (extensionStructure L p))
    (brauerPullback (extensionProjection L p)) (by
      rintro _ ⟨a,rfl⟩
      refine ⟨brauerPullback (fieldExtensionMap L) a,?_⟩
      rw [← AddMonoidHom.comp_apply, ← brauerPullback_comp, ← AddMonoidHom.comp_apply,
        ← brauerPullback_comp]
      exact congrArg (fun f => brauerPullback f a) pullback.condition.symm)

theorem restrictModulo_mk (L : Type) [Field L] [Algebra k L] (a : Br X) :
    restrictModulo p L (modConstants p a) =
      modConstants (extensionStructure L p) (brauerPullback (extensionProjection L p) a) := rfl

/-- Testing on a chosen algebraic closure agrees with testing on Lean's
algebraic closure for the extended field. -/
theorem geometric_zero_over (b : L →ₐ[k] AlgebraicClosure k)
    (u : H (scalarExtension L p) n 2)
    (h : rootsPullback (scalarMap p b) n 2 u = 0) :
    geomRestriction (extensionStructure L p) n u = 0 := by
  let Ω := AlgebraicClosure k
  letI : Algebra L Ω := b.toRingHom.toAlgebra
  haveI : IsScalarTower k L Ω := IsScalarTower.of_algebraMap_eq' b.comp_algebraMap.symm
  haveI : IsAlgClosure L Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) L⟩
  let q := extensionStructure L p
  let f : scalarExtension Ω p ≅ scalarExtension Ω q := (scalarMap_square p b).isoPullback
  have hf : f.hom ≫ extensionProjection Ω q = scalarMap p b :=
    (scalarMap_square p b).isoPullback_hom_fst
  have he : rootsPullback (extensionProjection Ω q) n 2 u = 0 := by
    apply (roots_bijective f.hom n 2).1
    rw [map_zero,← AddMonoidHom.comp_apply,← rootsPullback_comp,hf,h]
  let e := IsAlgClosure.equiv L Ω (AlgebraicClosure L)
  change rootsPullback (extensionProjection (AlgebraicClosure L) q) n 2 u = 0
  rw [← Adic.closureIso_fst e q,rootsPullback_comp,AddMonoidHom.comp_apply,he,map_zero]

/-- Changing the chosen algebraic closure does not alter first Kummer
vanishing. In particular there is no need to assume Brauer finiteness
over the larger field. -/
theorem first_zero_over (b : L →ₐ[k] AlgebraicClosure k)
    (hz : FirstZero p n) : FirstZero (extensionStructure L p) n := by
  let Ω := AlgebraicClosure k
  letI : Algebra L Ω := b.toRingHom.toAlgebra
  haveI : IsScalarTower k L Ω := IsScalarTower.of_algebraMap_eq' b.comp_algebraMap.symm
  haveI : IsAlgClosure L Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) L⟩
  let q := extensionStructure L p
  let f : scalarExtension Ω p ≅ scalarExtension Ω q := (scalarMap_square p b).isoPullback
  let e := IsAlgClosure.equiv L Ω (AlgebraicClosure L)
  let a := f.hom ≫ (Adic.closureIso e q).inv
  exact ⟨fun x y => (roots_bijective a n 1).1 (hz.elim _ _)⟩

variable [NumberField k] [Module.Finite k L]

/-- At a single level split over M, all arithmetic Kummer classes over L
descend modulo constants. The arithmetic lift may use a larger modulus,
which does not change the underlying Brauer class. -/
theorem descend_kummer_modulo_of_first (hp : Variety p) (hz : ∀ m : ℕ, 0 < m → FirstZero p m) (hn : 0 < n)
    {M : Level k} (surj : Function.Surjective (rootsPullback (toLevel p M) n 2))
    (disj : IsField (M ⊗[k] L)) (v : H (scalarExtension L p) n 2) :
    modConstants (extensionStructure L p) (kummerBrauer _ n hn v) ∈ (restrictModulo p L).range := by
  haveI := hp.proper p
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  haveI : NumberField L := NumberField.of_module_finite k L
  let b : L →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  obtain ⟨m,hm,e,x,hx⟩ := invariant_lift p hn (hz n hn)
    ⟨_,invariant_of_disjoint p surj disj b v⟩
  let q := extensionStructure L p
  let u := rootsPullback (extensionProjection L p) m 2 x - increase e v
  have hu : u ∈ (geomRestriction q m).ker := by
    apply AddMonoidHom.mem_ker.mpr
    apply geometric_zero_over p b
    dsimp only [u]
    rw [map_sub,← AddMonoidHom.comp_apply,← rootsPullback_comp,scalarMap_fst,increase_pull]
    exact sub_eq_zero.mpr hx
  haveI : Smooth q := inferInstanceAs (Smooth (pullback.snd p (fieldExtensionMap L)))
  haveI : IsProper q := inferInstanceAs (IsProper (pullback.snd p (fieldExtensionMap L)))
  haveI : GeometricallyIntegral q :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd p (fieldExtensionMap L)))
  obtain ⟨a,ha⟩ := geometric_kernel hm (first_zero_over p b (hz m hm)) hu
  dsimp only [u,q] at ha
  refine ⟨modConstants p (kummerBrauer X m hm x),?_⟩
  rw [restrictModulo_mk,kummerBrauer_natural,← increase_brauer e hn hm v,
    ← sub_eq_zero,← map_sub,← map_sub,← ha,← kummerBrauer_natural]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩

end
end ConjectureE.Transfer
