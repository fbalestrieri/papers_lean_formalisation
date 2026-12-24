import ConjectureE.EtaleFibre.SectionTopology
import ConjectureE.EtaleFibre.EtaleHilbert

/-! # Transitive specialization of integral finite étale algebras -/

open Filter Topology CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace ConjectureE.EtaleFibre
open Hilbert LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {A E Ω B : Type} [CommRing A] [CommRing B]
    [Field E] [Field Ω] [Algebra A Ω] [Algebra A E]

theorem extend_embedding [IsDomain B] [Algebra A B] [Algebra.IsAlgebraic A E] [IsAlgClosed Ω]
    (inj : Function.Injective (algebraMap A B)) (x : B →ₐ[A] E) (y : B →ₐ[A] Ω)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ f : E →ₐ[A] Ω, f.comp x = y := by
  letI : Algebra B E := x.toRingHom.toAlgebra
  letI : Algebra B Ω := y.toRingHom.toAlgebra
  letI : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun a => (x.commutes a).symm
  letI : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun a => (y.commutes a).symm
  haveI : Module.IsTorsionFree B E := Module.isTorsionFree_iff_algebraMap_injective.mpr hx
  haveI : Module.IsTorsionFree B Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr hy
  haveI : Algebra.IsAlgebraic B E := Algebra.IsAlgebraic.extendScalars inj
  let f : E →ₐ[B] Ω := IsAlgClosed.lift
  exact ⟨f.restrictScalars A, AlgHom.ext fun b => f.commutes b⟩

/-- An integral cover has transitive geometric generic fibre. -/
theorem generic_transitive [IsDomain A] [Algebra.IsAlgebraic A Ω] [IsAlgClosed Ω]
    (inj : Function.Injective (algebraMap A Ω)) (C : Cover A) [IsDomain C.B]
    (x y : Points C Ω) : ∃ g : Fundamental A Ω, onFibre C g x = y := by
  haveI : Module.IsTorsionFree A Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  have hi : Function.Injective (algebraMap A C.B) := by
    intro a b h
    apply inj
    rw [← x.commutes,← x.commutes,h]
  obtain ⟨f,hf⟩ := extend_embedding hi x y (injective_integral inj x) (injective_integral inj y)
  let σ := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  exact ⟨fibreAction σ,hf⟩

def TransitiveAt (C : Cover A) (q : A →+* ℚ) : Prop :=
  letI := residueAlgebra q
  ∀ x y : Points C Closure, ∃ σ : Absolute, ∀ b, σ (x b) = y b

variable {ι : Type} [Algebra (Parameters ι) A]

theorem transitive_at (P : Parameters ι) (hp : P ≠ 0) [IsLocalization.Away P A]
    (C : Cover A) [IsDomain C.B] :
    Large P (fun t => ∀ h : MvPolynomial.eval t P ≠ 0, TransitiveAt C (rationalPoint A P t h)) := by
  classical
  have nd := Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hp)
  letI : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A nd
  let K := FractionRing A
  let L := AlgebraicClosure K
  have inj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  haveI : Algebra.IsAlgebraic A L := (IsFractionRing.comap_isAlgebraic_iff (K := K)).mpr inferInstance
  let χ : Fundamental A L →* _ := onFibre C
  apply (full_large P hp inj χ (open_kernel C)).mono
  intro t ht full h
  let q := rationalPoint A P t ht
  letI := residueAlgebra q
  obtain ⟨T⟩ := rational_path inj q
  let e := (pathOfIso T).transport C
  intro x y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  obtain ⟨g,hg⟩ := generic_transitive inj C a b
  have hm : χ g ∈ (χ.comp (sectionAt q T)).range := by
    rw [full q (rationalPoint_comp _ _ _) T]
    exact ⟨g,rfl⟩
  obtain ⟨σ,hσ⟩ := hm
  refine ⟨σ,fun c => ?_⟩
  have he : onFibre C (sectionAt q T σ) = onFibre C g := hσ
  exact (sectionAt_apply q T σ C a c).symm.trans (by rw [he,hg])

end
end ConjectureE.EtaleFibre
