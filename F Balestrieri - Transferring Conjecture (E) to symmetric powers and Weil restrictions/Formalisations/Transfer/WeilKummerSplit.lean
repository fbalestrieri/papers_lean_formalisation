import Transfer.WeilKummerProduct
import Transfer.WeilKummerDescent
import ConjectureE.ProjectiveSpace.WeilProjectivity

/-! # The single-factor Brauer map in §6

After extension to the algebraic closure, a Weil restriction is a
product indexed by the embeddings of its structure field. This realizes
the sum of geometric pullbacks as the isomorphism of Kummer groups.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Weil.Kummer
open SheafLift SheafLift.Third SheafLift.RootTrace Infinitesimal Brauer
open ConjectureE.Weil ProjectiveWeil WeilEvaluation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Algebra k K] [Module.Finite k K]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ space K)
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]
  {n : ℕ}

local notation "F" => AlgebraicClosure k
local notation "W" => structureMap b p (i := j)
local notation "ε" => ProjectiveWeil.evaluation b p (i := j)

def closureEmbedding (k : Type) [Field k] [NumberField k] : AlgebraicClosure k →+* ℂ := by
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) :=
    Algebra.IsAlgebraic.trans ℚ k (AlgebraicClosure k)
  exact (IsAlgClosed.lift : AlgebraicClosure k →ₐ[ℚ] ℂ).toRingHom

section
variable {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsAlgClosure k Ω]

omit [NumberField K] in
/-- Every conjugate has the same vanishing in degree one. -/
theorem first_conjugate_over (hz : FirstZero p n) (a : K →ₐ[k] Ω) :
    Subsingleton (H (pullback p (rho splitEmbeddings a)) n 1) := by
  rw [rho_eq]
  letI : Algebra K Ω := a.toRingHom.toAlgebra
  haveI : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm
  haveI : IsAlgClosure K Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) K⟩
  let e := IsAlgClosure.equiv K Ω (AlgebraicClosure K)
  let f := (Adic.closureIso e p).hom
  exact ⟨fun x y => (roots_bijective f n 1).1 (hz.elim _ _)⟩

/-- The projective evaluation is the coordinate projection on each
geometric component. -/
theorem decomposition_over [CharZero Ω] (ιΩ : Ω →+* ℂ) (hp : Variety p) (hn : 0 < n) (hz : FirstZero p n) :
    Subsingleton (H (scalarExtension Ω W) n 1) ∧ Function.Bijective
      (pullSum (ConjectureE.Weil.geometricProjection W p ε (evaluation_over b p) (Ω := Ω)) n) := by
  let B (a : K →ₐ[k] Ω) := Over.mk (ProjectiveWeil.conjugate splitEmbeddings p a)
  have hv (a : K →ₐ[k] Ω) : Variety (B a).hom :=
    ProjectiveSpace.variety_extension p hp (rho splitEmbeddings a)
  obtain ⟨hfirst,hsecond⟩ := fan ιΩ B _
    (productLimit splitEmbeddings p b (i := j)) hv hn (first_conjugate_over p hz)
  refine ⟨hfirst,?_⟩
  exact pullSum_compare _ (fun a : K →ₐ[k] Ω =>
    (productProjection splitEmbeddings p b (i := j) a).val)
    (Equiv.refl _) (𝟙 _) (fun a => rhoArrow p a) (fun a => by
      rw [Category.id_comp]; exact projected_counit p a b j) hsecond

end

theorem decomposition (hp : Variety p) (hn : 0 < n) (hz : FirstZero p n) :
    FirstZero W n ∧ Function.Bijective
      (pullSum (ConjectureE.Weil.geometricProjection W p ε (evaluation_over b p) (Ω := F)) n) :=
  decomposition_over b p j (closureEmbedding k) hp hn hz

omit [NumberField K] [Module.Finite k K] in
/-- Variety structure for any basis and embedding of the source. -/
theorem variety (hp : Variety p) : Variety W := by
  haveI := hp.proper p
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  obtain ⟨hs,hg⟩ := ConjectureE.Weil.geometry b p j
  exact ⟨hs,ProjectiveSpace.projective_weil b p j,hg⟩

/-- Generation modulo constants by corestriction of the pullback along
the projective evaluation. -/
theorem single_generation (hp : Variety p) (hz : ∀ n : ℕ, 0 < n → FirstZero p n) :
    Function.Surjective (traceModulo W p ε (evaluation_over b p)) :=
  trace_surjective W p ε (evaluation_over b p) (variety b p j hp) hp
    (fun n hn => (decomposition b p j hp hn (hz n hn)).1) hz
    (fun n hn => (decomposition b p j hp hn (hz n hn)).2)

end
end ConjectureE.Transfer.Weil.Kummer
