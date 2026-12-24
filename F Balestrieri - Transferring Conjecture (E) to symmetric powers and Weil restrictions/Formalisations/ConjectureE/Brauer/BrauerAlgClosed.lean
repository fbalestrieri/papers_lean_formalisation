import ConjectureE.Brauer.BrauerProjection
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-! # The Brauer group of an algebraically closed field

Every nonempty étale test over such a field admits a section.
Consequently evaluation at the terminal test preserves epimorphisms,
the constant integer sheaf is projective, and higher cohomology vanishes.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Brauer
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The identity test is terminal in the small étale site. -/
abbrev topTest (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (inferInstance : Etale (𝟙 X))

def terminalTest (X : Scheme.{u}) : IsTerminal (topTest X) := by
  letI : ∀ U : X.Etale, Unique (U ⟶ topTest X) := fun U => {
    default := MorphismProperty.Over.homMk U.hom (Category.comp_id _)
    uniq := fun f => by
      apply MorphismProperty.Over.Hom.ext
      exact (Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f) }
  exact IsTerminal.ofUnique _

variable (K : Type u) [Field K] [IsAlgClosed K]

/-- Every nonempty étale test has a rational point. -/
theorem test_section (U : (Spec (.of K)).Etale) (u : U.left) :
    Nonempty (topTest (Spec (.of K)) ⟶ U) := by
  let f : U.left ⟶ Spec (.of K) := U.hom
  haveI : Etale f := U.prop
  haveI : JacobsonSpace U.left := LocallyOfFiniteType.jacobsonSpace f
  haveI : Nonempty U.left := ⟨u⟩
  obtain ⟨x,hx⟩ := (dense_iff_closure_eq.mpr (closure_closedPoints (X := U.left))).nonempty
  exact ⟨MorphismProperty.Over.homMk (pointOfClosedPoint f x hx)
    (pointOfClosedPoint_comp f x hx)⟩

/-- On the terminal object of this site, a local lift gives a global lift. -/
theorem epi_sections {F G : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    [Epi φ] : Function.Surjective (φ.hom.app (op (topTest (Spec (.of K))))) := by
  letI : Sheaf.IsLocallySurjective φ :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} φ).mpr inferInstance
  intro z
  obtain ⟨V,c,y,⟨l,hl⟩,_,_⟩ :=
    (etaleSieve_cover_iff _ _).mp (Presheaf.imageSieve_mem (Spec (.of K)).smallEtaleTopology φ.hom z)
      (IsLocalRing.closedPoint K)
  obtain ⟨s⟩ := test_section K V y
  refine ⟨F.obj.map s.op l, ?_⟩
  have h : s ≫ c = 𝟙 _ := (terminalTest (Spec (.of K))).hom_ext _ _
  rw [NatTrans.naturality_apply φ.hom, hl, ← ConcreteCategory.comp_apply,
    ← G.obj.map_comp, ← op_comp, h, op_id, G.obj.map_id, ConcreteCategory.id_apply]

/-- Projectivity of the constant integer sheaf follows from exactness of
global sections, using the degree-zero cohomology comparison. -/
theorem projective_integers :
    Projective ((constantSheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))) := by
  constructor
  intro F G f φ he
  let y : Sheaf.H.{u} G 0 := Ext.addEquiv₀.symm f
  let h := terminalTest (Spec (.of K))
  obtain ⟨x,hx⟩ := epi_sections K φ (Sheaf.H.equiv₀ G h y)
  let a : Sheaf.H.{u} F 0 := (Sheaf.H.equiv₀ F h).symm x
  have ha : Sheaf.H.map φ 0 a = y := by
    apply (Sheaf.H.equiv₀ G h).injective
    rw [← Sheaf.H.equiv₀_naturality, show Sheaf.H.equiv₀ F h a = x from
      (Sheaf.H.equiv₀ F h).apply_symm_apply x]
    exact hx
  refine ⟨Ext.addEquiv₀ a, ?_⟩
  rw [← Sheaf.H.addEquiv₀_map, ha]
  exact Ext.addEquiv₀.apply_symm_apply _

theorem higher_cohomology_zero (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Subsingleton (Sheaf.H.{u} F (n + 1)) := by
  haveI := projective_integers K
  exact Ext.subsingleton_of_projective _ _ n

theorem fieldBr_subsingleton : Subsingleton (FieldBr K) := by
  haveI : Subsingleton (Sheaf.H.{u} (multiplicativeGroup (Spec (.of K))) 2) :=
    higher_cohomology_zero K (multiplicativeGroup (Spec (.of K))) 1
  exact ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

theorem fieldBr_zero (a : FieldBr K) : a = 0 := (fieldBr_subsingleton K).elim _ _

section Real
variable {X : Scheme.{0}} (p : X ⟶ Spec (.of ℝ)) [LocallyOfFiniteType p]

theorem eval_complex_norm (z : ZeroCycle (ZeroCycle.extended ℂ p)) (b : Br X) :
    eval p (ZeroCycle.norm ℂ p z) b = 0 := by
  rw [eval_norm, fieldBr_zero ℂ (eval _ z _), map_zero]

theorem real_two_smul (b : FieldBr ℝ) : (2 : ℕ) • b = 0 := by
  have h := BrauerFibreTrace.fieldTransfer_pullback (algebraMap ℝ ℂ)
    (RingHom.finite_algebraMap.mpr inferInstance) b
  rw [fieldBr_zero ℂ (brauerPullback _ b), map_zero] at h
  change 0 = fieldDegree (algebraMap ℝ ℂ) • b at h
  rw [fieldDegree_algebraMap, Complex.finrank_real_complex] at h
  exact h.symm

end Real
end
end ConjectureE.Brauer
