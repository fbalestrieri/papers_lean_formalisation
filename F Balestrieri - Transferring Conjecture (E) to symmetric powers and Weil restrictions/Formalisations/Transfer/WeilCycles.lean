import ConjectureE.CurveMap.PointDivision

/-!
# Lemma 4.1. Descent of the external product on zero-cycles

In characteristic zero the points of a variety over an algebraic closure lie
above each closed point with cardinality its degree. A cycle is therefore a
finitely supported integer-valued function on geometric points, constant over
each closed point. Use the product of those functions to construct the
nonadditive Weil transfer before passing to rational equivalence.
-/

open AlgebraicGeometry CategoryTheory
open FreeAbelianGroup (coeff)
open scoped Classical
noncomputable section

namespace ConjectureE.Transfer.Weil

open ZeroCycle
variable {K L : Type} [Field K] [Field L] {X R : Scheme.{0}}
    {p : X ⟶ Spec (.of K)} {q : R ⟶ Spec (.of L)}

/-- Geometric points with the projection that forgets the embedding of the
residue field. The multiplicities here are cardinalities, not lengths. -/
structure GeometricPoints (p : X ⟶ Spec (.of K)) (A : Type*) where
  proj : A → ClosedPoint X
  card : ∀ x, (Nat.card {a // proj a = x} : ℤ) = degree p (point x)

namespace GeometricPoints

variable {A : Type*} (P : GeometricPoints p A) [LocallyOfFiniteType p]

theorem fibre (x : ClosedPoint X) :
    Nonempty {a // P.proj a = x} ∧ Finite {a // P.proj a = x} := by
  apply Nat.card_pos_iff.mp
  rw [← Int.natCast_pos, P.card]
  exact degree_point_pos p x

theorem onto : Function.Surjective P.proj := by
  intro x
  obtain ⟨⟨a,ha⟩⟩ := (P.fibre x).1
  exact ⟨a,ha⟩

theorem finite_support (z : ZeroCycle X) :
    Function.HasFiniteSupport (fun a => coeff (P.proj a) z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp [Function.HasFiniteSupport]
  | of x =>
    have hf : {a | P.proj a = x}.Finite := Set.finite_coe_iff.mp (P.fibre x).2
    refine hf.subset ?_
    intro a ha
    change FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of x) (P.proj a) ≠ 0 at ha
    exact (by simpa [FreeAbelianGroup.toFinsupp_of,Finsupp.single_apply,eq_comm] using ha)
  | neg z hz =>
    simp only [map_neg]
    exact hz.neg
  | add z w hz hw =>
    simp only [map_add]
    exact hz.add hw

/-- Count degree as a sum over all geometric points, including for signed cycles. -/
theorem sum_coeff (z : ZeroCycle X) :
    ∑ᶠ a : A, coeff (P.proj a) z = degree p z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    let S : Set A := {a | P.proj a = x}
    haveI : Finite S := (P.fibre x).2
    have hS : S.Finite := Set.finite_coe_iff.mp inferInstance
    change ∑ᶠ a : A, FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of x) (P.proj a) =
      degree p (point x)
    simp only [FreeAbelianGroup.toFinsupp_of,Finsupp.single_apply]
    rw [finsum_eq_sum_of_support_subset_of_finite _ _ hS, ← P.card x]
    · have h (a : A) (ha : a ∈ hS.toFinset) : x = P.proj a :=
        Eq.symm (hS.mem_toFinset.mp ha)
      rw [Finset.sum_congr rfl (fun a ha => if_pos (h a ha)), Finset.sum_const,
        nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card S hS]
      rfl
    · intro a ha
      simpa [S,Function.mem_support,eq_comm] using ha
  | neg z hz => rw [map_neg, ← hz, ← finsum_neg_distrib]; simp only [map_neg]
  | add z w hz hw =>
    simp only [map_add]
    rw [finsum_add_distrib (P.finite_support z) (P.finite_support w),hz,hw]

end GeometricPoints

variable {I : Type} [Fintype I] {A : I → Type*} {B : Type*}

/-- Data on geometric points of a Weil restriction. Changing the embedding of
a residue field permutes the factors without changing their underlying closed
points. -/
structure Splitting (p : X ⟶ Spec (.of K)) (q : R ⟶ Spec (.of L)) (A : I → Type*) (B : Type*) where
  source : ∀ i, GeometricPoints p (A i)
  target : GeometricPoints q B
  split : B ≃ (∀ i, A i)
  permute : ∀ b c, target.proj b = target.proj c →
    ∃ σ : Equiv.Perm I, ∀ i, (source i).proj (split b i) =
      (source (σ i)).proj (split c (σ i))

namespace Splitting

variable (D : Splitting p q A B) [LocallyOfFiniteType p] [LocallyOfFiniteType q]

/-- Multiplicity of the exterior product at a tuple of geometric points. -/
def weight (z : ZeroCycle X) (a : ∀ i, A i) : ℤ :=
  ∏ i, coeff ((D.source i).proj (a i)) z

omit [LocallyOfFiniteType q] in
theorem weight_support (z : ZeroCycle X) :
    Function.support (D.weight z) ⊆
      ↑(Fintype.piFinset fun i => Set.Finite.toFinset ((D.source i).finite_support z)) := by
  intro a ha
  refine Fintype.mem_piFinset.mpr fun i => Set.Finite.mem_toFinset _ |>.mpr ?_
  exact fun h => ha (Finset.prod_eq_zero (Finset.mem_univ i) h)

omit [LocallyOfFiniteType q] in
theorem weight_sum (z : ZeroCycle X) :
    ∑ᶠ a, D.weight z a = degree p z ^ Fintype.card I := by
  rw [finsum_eq_sum_of_support_subset _ (D.weight_support z)]
  unfold weight
  rw [← Finset.prod_univ_sum _ (fun i a => coeff ((D.source i).proj a) z),
    ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun i _ =>
    (finsum_eq_sum _ ((D.source i).finite_support z)).symm.trans ((D.source i).sum_coeff z)

/-- Choose one embedding of each residue field. Independence of this choice
follows from the permutation identity in `coeff_cycle`. -/
def liftPoint (x : ClosedPoint R) : B := Classical.choose (D.target.onto x)

omit [Fintype I] [LocallyOfFiniteType p] in
theorem proj_liftPoint (x : ClosedPoint R) : D.target.proj (D.liftPoint x) = x :=
  Classical.choose_spec (D.target.onto x)

theorem descended_support (z : ZeroCycle X) :
    Function.HasFiniteSupport (fun x => D.weight z (D.split (D.liftPoint x))) := by
  have hf : (Function.support (D.weight z)).Finite :=
    Set.Finite.subset (Finset.finite_toSet _) (D.weight_support z)
  have hi : Function.Injective D.liftPoint := Function.LeftInverse.injective D.proj_liftPoint
  exact hf.preimage (D.split.injective.comp hi).injOn

/-- The descended cycle on the Weil restriction. -/
def cycle (z : ZeroCycle X) : ZeroCycle R :=
  (FreeAbelianGroup.equivFinsupp _).symm
    (Finsupp.ofSupportFinite _ (D.descended_support z))

theorem coeff_cycle (z : ZeroCycle X) (b : B) :
    coeff (D.target.proj b) (D.cycle z) = ∏ i, coeff ((D.source i).proj (D.split b i)) z := by
  change FreeAbelianGroup.equivFinsupp _ (D.cycle z) _ = _
  rw [cycle,AddEquiv.apply_symm_apply,Finsupp.ofSupportFinite_coe]
  obtain ⟨σ,hσ⟩ := D.permute _ b (D.proj_liftPoint _)
  exact Fintype.prod_equiv σ _ _ fun i => congrArg (fun x => coeff x z) (hσ i)

/-- The degree identity of Lemma 4.1(ii) on cycles. -/
theorem degree_cycle (z : ZeroCycle X) :
    degree q (D.cycle z) = degree p z ^ Fintype.card I := by
  rw [← D.target.sum_coeff, ← D.weight_sum]
  exact finsum_eq_of_bijective D.split D.split.bijective (D.coeff_cycle z)

/-- The congruence of Lemma 4.1(iii) descends integrally, even for moduli
dividing the degree of the splitting field. -/
theorem cycle_congr (z w : ZeroCycle X) (n : ℕ) :
    ∃ c : ZeroCycle R, D.cycle (z + n • w) - D.cycle z = n • c := by
  apply CurveMap.coeff_division
  intro x
  obtain ⟨b,rfl⟩ := D.target.onto x
  change (n : ℤ) ∣ coeff _ _
  rw [map_sub,D.coeff_cycle,D.coeff_cycle,← ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp [map_add,map_nsmul]

end Splitting
end ConjectureE.Transfer.Weil
