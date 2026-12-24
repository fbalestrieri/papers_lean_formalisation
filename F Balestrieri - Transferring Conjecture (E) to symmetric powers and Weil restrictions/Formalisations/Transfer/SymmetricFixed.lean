import Transfer.SymmetricBridge
import Transfer.SymmetricMove
import Transfer.SymmetricRealisation
import Transfer.SymmetricSingle

/-! Primary Brauer tests on a chosen open of a smooth projective
model of a symmetric power. The test tuple lies in the prescribed open. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
open ConjectureEGeometry.WeilEvaluation
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra MarkedCycleFibre.algebra
  MarkedCycleFibre.finite MarkedCycleFibre.closed ZeroCycle.finite_over_base

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  {X Y : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k} [IsProper p] [IsProper q]
open ConjectureEGeometry.AuxiliaryIncidence ConjectureEGeometry.CorrespondenceCycles
open ConjectureEGeometry.FlatCurvePullback
namespace Symmetric

variable {σ : Type} {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)}
  [IsClosedImmersion i] {m : ℕ} {l : Fin m} (M : MarkedResolution p i l)

local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "p₁" => structureMap L p
local notation "s₁" => structureMap L M.s

variable {U : Scheme.{0}} (j : U ⟶ (globalConfiguration p (i := i) (Fin m)).toScheme) [IsOpenImmersion j]
  [Nonempty U] (a : U ⟶ Y) [IsOpenImmersion a]
  (ha : a ≫ q = j ≫ configurationStructure p (i := i) (Fin m))
local notation "q₁" => structureMap L q

variable [∀ v : Place L, Algebra k v.FieldAt]
  [∀ v : Place L, IsScalarTower k L v.FieldAt]

omit [NumberField k] in
theorem sum_of_marked (hp : Variety p) (S : Set (Place L)) (hS : S.Finite)
    {A : Set (Br (extended L p))} (hA : A.Finite) {w : Points (s₁)}
    (hw : ∀ b ∈ A, completedBrauerManin (s₁) (residues (targets (s₁) w))
      ((M.diagram.extend L).trace b) = 0)
    {N : ℕ+} (C : ∀ v, LocalData M v (w v) N) (hc : ∀ v, (C v).y = w v) :
    ∃ T : Finset (Place L), S ⊆ T ∧ GoodOutside (p₁) T A ∧
      ∀ b ∈ A, localSum (p₁) T (fun v => (C v).cycle) b = 0 := by
  classical
  let D := M.diagram.extend L
  let E (b : Br (extended L p)) :=
    {v | ∃ x, invariant (s₁) local_line (canonical L) v x (D.trace b) ≠ 0}
  have hE (b : Br (extended L p)) (_ : b ∈ A) : (E b).Finite :=
    finite_invariant (s₁) local_line (canonical L) (finite_evaluation (s₁)) (D.trace b)
  have hp' : Variety (p₁) := ProjectiveSpace.variety_extension p hp (toBase k L)
  obtain ⟨T, hT, hs, hg⟩ := lemma_2_3 (p₁) hp' A hA _ (hS.union (hA.biUnion hE))
  refine ⟨hT.toFinset, fun v hv => hT.mem_toFinset.mpr (hs (.inl hv)),
    fun v hv => hg v (fun h => hv (hT.mem_toFinset.mpr h)), ?_⟩
  intro b hb
  let f (v) := invariant (s₁) local_line (canonical L) v (targets _ w v) (D.trace b)
  have hf : ∑ᶠ v, f v = 0 := hw b hb
  have H : Function.support f ⊆ (↑hT.toFinset : Set (Place L)) :=
    fun v hv => hT.mem_toFinset.mpr (hs (.inr (Set.mem_biUnion (t := E) hb ⟨_,hv⟩)))
  rw [finsum_eq_sum_of_support_subset f H] at hf
  refine Eq.trans ?_ hf
  apply Finset.sum_congr rfl
  intro v _
  have hq : D.atPlace v (targets _ w v) = localClass (p₁) v (C v).cycle := by
    have e := marked_class M v (C v).y (C v).comm (C v).marked
    rw [hc] at e
    exact e
  apply congrArg (canonical L v)
  change _ = localEval (s₁) v (local_line v) (targets _ w v) (D.trace b)
  rw [← D.evaluate, hq, localEval_cycle]

include ha in
/-- Simultaneous movement, keeping the class on Y and arranging the
identities of local sums on X for exactly the selected tests. -/
theorem move_on_open [Module.Finite k L] (hp : Variety p) (hq : Variety q)
    (ht : ∀ n : ℕ, 0 < n → ∀ x : Pic.H (geometricSpace p), n • x = 0 → x = 0)
    {P : Finset ℕ} (n : ℕ+) (S : Set (Place L)) (hS : S.Finite)
    (t : Points (q₁)) (ho : PrimaryOrthogonal (q₁) P t)
    {A : Set (Br (extended L p))} (hA : A.Finite) (hP : ∀ b ∈ A, Primary P b) :
    ∃ (y : Points (q₁)) (u : ∀ v : Place L, space v.FieldAt ⟶ U)
      (w : Points (s₁)) (C : ∀ v, LocalData M v (w v) n) (T : Finset (Place L)),
      S ⊆ T ∧ GoodOutside (p₁) T A ∧
      (∀ b ∈ A, localSum (p₁) T (fun v => (C v).cycle) b = 0) ∧
      (∀ v, (C v).u = u v ≫ j) ∧
      (∀ v, (y v).val ≫ ZeroCycle.projection v.FieldAt (q₁) ≫ ZeroCycle.projection L q =
        u v ≫ a) ∧
      (∀ v, ModN.mkQ n.val (RationalPoint.cls _ (y v)) =
        ModN.mkQ n.val (RationalPoint.cls _ (t v))) := by
  let D := M.diagram.extend L
  have hw : Nonempty (W).toScheme := ⟨j (Classical.arbitrary U)⟩
  have van := first_extend (L := L) (first_marked M hp (first_of_picard hp ht) hw)
  have hz : ∀ c ∈ D.trace '' A, Primary P c := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨r, hr⟩ := hP b hb
    exact ⟨r, by rw [← map_nsmul, hr, map_zero]⟩
  let B := (via M j a ha).change L
  obtain ⟨y, b, w, hy, hw', hcongr, hsum⟩ := B.move_tests
    (ProjectiveSpace.variety_extension M.s M.variety (toBase k L))
    (ProjectiveSpace.variety_extension q hq (toBase k L)) van t ho (hA.image D.trace) hz n
  let u := fun v => b v ≫ ZeroCycle.projection L ((j ≫ M.o) ≫ M.s)
  have hu (v) : (w v).val ≫ ZeroCycle.projection v.FieldAt (s₁) ≫ ZeroCycle.projection L M.s =
      (u v ≫ j) ≫ M.o := by
    rw [← Category.assoc, hw', Category.assoc, via_left]
    simp only [u, Category.assoc]
  choose C hc he using fun v => local_matching M v (w v) _ (hu v) n
  obtain ⟨T, hs, hg, hz'⟩ := sum_of_marked M hp S hS hA (w := w)
    (fun d hd => hsum _ ⟨d,hd,rfl⟩) C hc
  refine ⟨y, u, w, C, T, hs, hg, hz', he, ?_, hcongr⟩
  intro v
  rw [← Category.assoc, hy, Category.assoc, via_right]
  exact (Category.assoc ..).symm

end Symmetric
end
end ConjectureE.Transfer
