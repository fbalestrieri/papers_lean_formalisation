import Transfer.DegreeOne

/-! # The two transfer statements and the geometry needed to apply them

Theorems 1.2 and 1.3 concern exactness after every finite extension.
For the symmetric power, the model and the full symmetric
quotient need only share a nonempty open.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.AuxiliaryProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic GeometricModels
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    {X Y : Scheme.{0}}

/-- Conjecture (E) after every finite extension of the structure field. -/
def ExactAfter (p : X ⟶ Spec (.of k)) [IsProper p] : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [Algebra k L] [Module.Finite k L],
    ConjectureEExact (structureMap L p)

/-- A common nonempty open over the given field. On integral varieties
the two images are automatically dense. -/
def CommonOpen (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) : Prop :=
  ∃ (U : Scheme.{0}) (_ : Nonempty U) (j : U ⟶ X) (i : U ⟶ Y),
    IsOpenImmersion j ∧ IsOpenImmersion i ∧ j ≫ p = i ≫ q

/-- At m = 1 use X itself. For m ≥ 2 use the full symmetric quotient,
which also describes the power of a point. -/
def SymmetricModel (p : X ⟶ Spec (.of k)) (m : ℕ) (q : Y ⟶ Spec (.of k)) : Prop :=
  (m = 1 ∧ CommonOpen p q) ∨ (2 ≤ m ∧
    ∃ (d : ℕ) (i : X ⟶ Proj (projGrading k d)) (_ : IsClosedImmersion i),
      i ≫ projectiveStructure k d = p ∧
      CommonOpen (quotientStructure p (i := i) (Set.univ : Set (Equiv.Perm (Fin m)))) q)

omit [NumberField K] in
/-- Geometric hypotheses for the explicit representing scheme in Theorem 1.3. -/
theorem weil_variety [Algebra k K] [Module.Finite k K] (p : X ⟶ Spec (.of K))
    (hp : Variety p) {d : ℕ} (i : X ⟶ Proj (projGrading K d)) [IsClosedImmersion i] :
    Variety (ProjectiveWeil.structureMap (Module.finBasis k K) p (i := i)) := by
  haveI := hp.proper p
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  obtain ⟨hs,hg⟩ := ConjectureE.Weil.geometry (Module.finBasis k K) p i
  exact ⟨hs,ProjectiveSpace.projective_weil (Module.finBasis k K) p i,hg⟩

/-- Target of Theorem 1.2 for X/k. -/
def SymmetricPowers (p : X ⟶ Spec (.of k)) [IsProper p] : Prop :=
  Variety p → ExactAfter p → FiniteOverExtensions p →
    ∀ (m : ℕ), 1 ≤ m → ∀ (Y : Scheme.{0}) (q : Y ⟶ Spec (.of k)) [IsProper q],
      Variety q → SymmetricModel p m q → ExactAfter q

/-- Target of Theorem 1.3 for X/K and K/k. The conclusion ranges over all
finite extensions of k, including those for which the tensor product splits. -/
def WeilRestrictions (k : Type) [Field k] [NumberField k] [Algebra k K] [Module.Finite k K]
    (p : X ⟶ Spec (.of K)) [IsProper p] : Prop :=
  ∀ hp : Variety p, ExactAfter p → FiniteOverExtensions p →
    ∀ (d : ℕ) (i : X ⟶ Proj (projGrading K d)) [IsClosedImmersion i],
      i ≫ projectiveStructure K d = p →
      letI := (weil_variety (k := k) p hp i).proper _
      ExactAfter (ProjectiveWeil.structureMap (Module.finBasis k K) p (i := i))

/-- §5 and §6 use the same prime set for every finite extension:
base change of the reference class preserves its degree. -/
theorem uniform_primary {p : X ⟶ Spec (.of k)} [IsProper p]
    (hp : Variety p) (hE : ExactAfter p) (fin : FiniteOverExtensions p)
    (x : ClosedPoint X) (N : ℕ+) (P : Finset ℕ)
    (primes : ∀ l : ℕ, Nat.Prime l → l ∣ N.val * (degree p (point x)).toNat → l ∈ P)
    (L : Type) [Field L] [NumberField L] [Algebra k L] [Module.Finite k L]
    (t : Points (structureMap L p)) (ht : PrimaryOrthogonal (structureMap L p) P t) :
    ∃ a : CH0 (structureMap L p), CH0.degree _ a = 1 ∧ ∀ v,
      ModN.mkQ N.val (CH0.scalarExtension v.FieldAt _ a) =
        ModN.mkQ N.val (RationalPoint.cls (Adelic.over (structureMap L p) v) (t v)) := by
  haveI : Finite (ModuloConstants (structureMap L p)) := fin L
  have hv : Variety (structureMap L p) := ProjectiveSpace.variety_extension p hp (toBase k L)
  let c := CH0.scalarExtension L p (CH0.mk p (point x))
  have hd : CH0.degree _ c = degree p (point x) := CH0.scalarExtension_degree L p _
  exact lemma_3_5 _ hv (hE L) c (hd.symm ▸ degree_point_pos p x) N P
    (by rw [hd]; exact primes) t ht

end
end ConjectureE.Transfer
