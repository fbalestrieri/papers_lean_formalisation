import ConjectureE.ComparisonTheory.GeometricKummerFiniteness
import ConjectureE.Weil.ConjugateProjections
import ConjectureE.GeometricCohomology.TransportDescent

/-! # A single splitting field for the geometric Kummer group in Lemma 2.4 -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer
open SheafLift SheafLift.RootTrace Infinitesimal
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {k L : Type} [Field k] [Field L] [Algebra k L] {X : Scheme.{0}} (p : X ⟶ space k) {n : ℕ}

/-- When the tensor product is a field, two prescribed embeddings can be
extended together. Here one embedding is left fixed. -/
theorem disjoint_automorphism {M Ω : Type} [Field M] [Field Ω] [Algebra k M] [Algebra k Ω]
    [Normal k Ω] (disj : IsField (M ⊗[k] L)) (a : M →ₐ[k] Ω) (b : L →ₐ[k] Ω)
    (σ : Gal(Ω/k)) :
    ∃ τ : Gal(Ω/k), τ.toAlgHom.comp a = σ.toAlgHom.comp a ∧ τ.toAlgHom.comp b = b := by
  letI : Field (M ⊗[k] L) := disj.toField
  let f (u : M →ₐ[k] Ω) : M ⊗[k] L →ₐ[k] Ω :=
    Algebra.TensorProduct.lift u b (fun _ _ => Commute.all _ _)
  obtain ⟨τ,hτ⟩ := Weil.transitive_embeddings (f a) (f (σ.toAlgHom.comp a))
  refine ⟨τ,AlgHom.ext (fun x => ?_),AlgHom.ext (fun x => ?_)⟩
  · have he := DFunLike.congr_fun hτ (x ⊗ₜ[k] (1 : L))
    simpa only [f, AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one] using he
  · have he := DFunLike.congr_fun hτ ((1 : M) ⊗ₜ[k] x)
    simpa only [f, AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul] using he

/-- All the geometric degree-two classes at a fixed level come from a
single finite Galois extension. -/
theorem kummer_splitting [NumberField k] (hp : Variety p) (hn : 0 < n) :
    ∃ M : Level k, Function.Surjective (rootsPullback (toLevel p M) n 2) := by
  haveI := hp.proper p
  haveI := ComparisonTheory.finite_geometric_h2 p hp hn
  choose D v hv using fun x : GeometricH2 p n => EtaleScheme.finite_source (p := p) hn x
  obtain ⟨M,hM⟩ := Finite.bddAbove_range D
  refine ⟨M,fun x => ?_⟩
  have h : D x ≤ M := hM ⟨x,rfl⟩
  refine ⟨rootsPullback (down p h).left n 2 (v x),?_⟩
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,down_level]
  exact hv x

/-- The arithmetic class over a disjoint extension is geometrically
invariant already over the original number field. -/
theorem invariant_of_disjoint {M : Level k}
    (surj : Function.Surjective (rootsPullback (toLevel p M) n 2))
    (disj : IsField (M ⊗[k] L)) (b : L →ₐ[k] AlgebraicClosure k)
    (v : H (scalarExtension L p) n 2) :
    rootsPullback (scalarMap p b) n 2 v ∈ invariantH2 p n := by
  intro σ
  obtain ⟨τ,hτ,hb⟩ := disjoint_automorphism disj M.toIntermediateField.val b σ
  have he : scalarAutomorphism p τ ≫ toLevel p M = scalarAutomorphism p σ ≫ toLevel p M := by
    change scalarMap p τ.toAlgHom ≫ scalarMap p M.toIntermediateField.val =
      scalarMap p σ.toAlgHom ≫ scalarMap p M.toIntermediateField.val
    rw [scalarMap_comp, scalarMap_comp, hτ]
  have hf : scalarAutomorphism p τ ≫ scalarMap p b = scalarMap p b := by
    change scalarMap p τ.toAlgHom ≫ scalarMap p b = _
    rw [scalarMap_comp,hb]
  obtain ⟨z,hz⟩ := surj (rootsPullback (scalarMap p b) n 2 v)
  change rootsPullback (scalarAutomorphism p σ) n 2 _ = _
  rw [← hz, ← AddMonoidHom.comp_apply, ← rootsPullback_comp, ← he,
    rootsPullback_comp, AddMonoidHom.comp_apply, hz,
    ← AddMonoidHom.comp_apply, ← rootsPullback_comp, hf]

end
end ConjectureE.Transfer
