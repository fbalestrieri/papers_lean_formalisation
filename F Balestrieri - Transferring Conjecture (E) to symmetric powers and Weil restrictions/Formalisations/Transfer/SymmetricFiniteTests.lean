import Transfer.Preparation

/-! # The finite tests in Proposition 3.4

Use the duality of a finite flat diagram with its trace. In particular
this applies to the diagram of a marked resolution. Congruences need
only be checked at the places selected before choosing the local cycles.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000

variable {F : Type} [Field F] [NumberField F] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (.of F)} {s : Y ⟶ Spec (.of F)} [IsProper p] [IsProper s]
    (D : FlatDiagram s p) {P : Finset ℕ} {t : Points s}

/-- A finite collection of primary tests on X is controlled by a single
congruence level on the cycles of the correspondence. -/
theorem trace_tests (hp : Variety p) (ht : PrimaryOrthogonal s P t)
    {A : Set (Br X)} (hA : A.Finite) (hP : ∀ b ∈ A, Primary P b)
    (n : ℕ+) (S : Set (Place F)) (hS : S.Finite) :
    ∃ (T : Finset (Place F)) (N : ℕ+), S ⊆ T ∧ GoodOutside p T A ∧ n ∣ N ∧
      ∀ c : ∀ v, ZeroCycle (localScheme p v),
        (∀ v ∈ T, ModN.mkQ N.val (D.atPlace v (targets s t v)) =
          ModN.mkQ N.val (localClass p v (c v))) → ∀ b ∈ A, localSum p T c b = 0 := by
  classical
  obtain ⟨N,hn,hN⟩ := common_modulus A hA n
  let E (b : Br X) := {v | ∃ x, invariant s local_line (canonical F) v x (D.trace b) ≠ 0}
  have hE (b : Br X) (_ : b ∈ A) : (E b).Finite :=
    finite_invariant s local_line (canonical F) (finite_evaluation s) (D.trace b)
  obtain ⟨T,hT,hsub,hgood⟩ := lemma_2_3 p hp A hA _ (hS.union (hA.biUnion hE))
  refine ⟨hT.toFinset,N,fun v hv => hT.mem_toFinset.mpr (hsub (.inl hv)),
    fun v hv => hgood v (fun h => hv (hT.mem_toFinset.mpr h)),hn,?_⟩
  intro c hc b hb
  have hp' : Primary P (D.trace b) := by
    obtain ⟨r,hr⟩ := hP b hb
    exact ⟨r,by rw [← map_nsmul,hr,map_zero]⟩
  let f (v) := invariant s local_line (canonical F) v (targets s t v) (D.trace b)
  have hf : ∑ᶠ v, f v = 0 := ht _ hp'
  have hs : Function.support f ⊆ (↑hT.toFinset : Set (Place F)) :=
    fun v hv => hT.mem_toFinset.mpr (hsub (.inr (Set.mem_biUnion (t := E) hb ⟨_,hv⟩)))
  rw [finsum_eq_sum_of_support_subset f hs] at hf
  refine Eq.trans ?_ hf
  apply Finset.sum_congr rfl
  intro v hv
  have e := congrArg (evalMod (localEval p v (local_line v)) (hN b hb)) (hc v hv)
  rw [evalMod_mkQ,evalMod_mkQ,D.evaluate,localEval_cycle] at e
  exact congrArg (canonical F v) e.symm

end
end ConjectureE.Transfer
