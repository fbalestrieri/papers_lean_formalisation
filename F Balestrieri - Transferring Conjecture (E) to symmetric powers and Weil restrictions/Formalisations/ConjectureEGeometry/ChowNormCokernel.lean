import ConjectureEGeometry.ChowNormWeightComposition

/-! # Length comparison for finite extensions over a singular base

For A ⊆ B ⊆ U with B finite over the one-dimensional Noetherian domain A,
a finite birational modification U of B changes neither the A-length nor the
residue multiplicities of the section cut out by a nonzero b ∈ B. -/
open LinearMap
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
universe u v w
variable (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
variable (B : Type v) [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]

private theorem finiteLength_restrict_of_annihilator (M : Type*) [AddCommGroup M] [Module A M]
    [Module B M] [IsScalarTower A B M] [Module.Finite B M] (b : B) (hb : b ≠ 0) (kill : ∀ z : M, b • z = 0) :
    IsFiniteLength A M := by
  haveI : Module.Finite A M := Module.Finite.trans B M
  have nonzero : (Ideal.span {b} : Ideal B) ≠ ⊥ := fun h => hb (Ideal.span_singleton_eq_bot.mp h)
  obtain ⟨a,ma,ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.under_ne_bot A nonzero)
  obtain ⟨r,rep⟩ := Ideal.mem_span_singleton.mp (show algebraMap A B a ∈ Ideal.span {b} from ma)
  apply finiteLength_of_nonzero_annihilator M a ha
  intro z
  rw [← IsScalarTower.algebraMap_smul B a z,rep,mul_smul,kill]

/-- The section of any nonzero b on a finite curve algebra has finite length
over the base, also when the base and the algebra are nonnormal. -/
theorem finiteLength_section (b : B) (hb : b ≠ 0) : IsFiniteLength A (B ⧸ Ideal.span {b}) := by
  apply finiteLength_restrict_of_annihilator A B _ b hb
  intro z
  change (Ideal.Quotient.mk _ b) * z = 0
  simp

variable (U : Type w) [CommRing U] [IsDomain U] [Algebra B U] [Module.Finite B U]
  [Algebra A U] [IsScalarTower A B U]
variable (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra U L] [IsFractionRing U L] [IsScalarTower B U L]

include L in
/-- Multiplication by b on B and on any finite birational overring U has
the same cokernel length measured over the lower ring A. -/
theorem length_finite_birational_section (b : B) (hb : b ≠ 0) :
    Module.length A (B ⧸ Ideal.span {b}) = Module.length A (U ⧸ Ideal.span {algebraMap B U b}) := by
  let j := Algebra.linearMap B U
  have inj : Function.Injective (algebraMap B U) := by
    intro r s h
    apply IsFractionRing.injective B L
    rw [IsScalarTower.algebraMap_apply B U L,IsScalarTower.algebraMap_apply B U L,h]
  obtain ⟨c,hc,clears⟩ := exists_conductor (R := B) U L
  have colength : IsFiniteLength A (U ⧸ j.range) := by
    apply finiteLength_restrict_of_annihilator A B _ c hc
    intro z
    obtain ⟨v,rfl⟩ := j.range.mkQ_surjective z
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (clears v)
  let src := (PrincipalBaseChange.times b B).restrictScalars A
  let tgt := (PrincipalBaseChange.times b U).restrictScalars A
  have tm_inj : Function.Injective tgt := by
    intro x y he
    change b • x = b • y at he
    simp only [Algebra.smul_def] at he
    exact mul_left_cancel₀ (by simpa only [map_zero] using inj.ne hb) he
  have small : IsFiniteLength A (U ⧸ (j.restrictScalars A).range) := colength
  have eq := PrincipalBaseChange.length_coker_of_finite_colength (j.restrictScalars A) inj small src tgt tm_inj
    (by
      ext z
      change algebraMap B U (b*z) = b • algebraMap B U z
      rw [Algebra.smul_def,map_mul])
  have srcRange : src.range = (Ideal.span {b}).restrictScalars A := by
    ext z
    rw [Submodule.restrictScalars_mem,Ideal.mem_span_singleton]
    exact ⟨fun ⟨x,h⟩ => ⟨x,h.symm⟩,fun ⟨x,h⟩ => ⟨x,h.symm⟩⟩
  have tgtRange : tgt.range = (Ideal.span {algebraMap B U b}).restrictScalars A := by
    ext z
    rw [Submodule.restrictScalars_mem,Ideal.mem_span_singleton]
    change (∃ x : U, b • x = z) ↔ _
    simp only [Algebra.smul_def]
    exact ⟨fun ⟨x,h⟩ => ⟨x,h.symm⟩,fun ⟨x,h⟩ => ⟨x,h.symm⟩⟩
  rw [srcRange,tgtRange,(Submodule.Quotient.restrictScalarsEquiv A _).length_eq,
    (Submodule.Quotient.restrictScalarsEquiv A _).length_eq] at eq
  exact eq

end
end ConjectureEGeometry.ChowFiniteOrder
