import Transfer.ExtensionsFactors
import ConjectureE.Disc.SeparateArcs
import ConjectureE.Core.RationalChow

/-! # Prescribing local factors for Propositions 3.2 and 3.4

For each closed point of an effective cycle, include one copy of its
residue field per unit of multiplicity. An isomorphism of this product
with a product of local fields recovers rational points whose pushforwards
add up to the original cycle in the free abelian group.
-/

open AlgebraicGeometry CategoryTheory
namespace ConjectureE.Transfer
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {F : Type} [Field F] {Y : Scheme.{0}} (p : Y ⟶ Spec (.of F))

abbrev residueProduct (c : ZeroCycle Y) :=
  ∀ i : Disc.Index c, Disc.Residue p i.1.val

theorem point_sum_of_effective {c : ZeroCycle Y} (hc : c ∈ effective Y) :
    ∑ i : Disc.Index c, point i.1.val = c := by
  rw [Fintype.sum_sigma]
  have h := sum_count hc
  rw [← Finset.sum_coe_sort] at h
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin] using h

/-- Dimension of the local product prescribed by a possibly nonreduced
effective cycle, before any choice of global field. -/
theorem residueProduct_degree [LocallyOfFiniteType p] {c : ZeroCycle Y}
    (hc : c ∈ effective Y) :
    (Module.finrank F (residueProduct p c) : ℤ) = degree p c := by
  have h := congrArg (degree p) (point_sum_of_effective hc)
  rw [map_sum] at h
  unfold residueProduct
  rw [Module.finrank_pi_fintype,Nat.cast_sum]
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  rw [degree_point]
  rfl

variable [IsProper p] {J : Type} [Fintype J] (E : J → Type)
    [∀ j, Field (E j)] [∀ j, Algebra F (E j)] [∀ j, Module.Finite F (E j)]

/-- The arithmetic condition on the product of completions is enough
to prescribe the actual rational points of all factors and their weighted
pushforwards. The equivalence of factors used for the points is induced
by the given algebra map. -/
theorem recover_local_cycle {c : ZeroCycle Y} (hc : c ∈ effective Y)
    (f : residueProduct p c ≃ₐ[F] (∀ j, E j)) :
    ∃ (σ : J ≃ Disc.Index c) (e : ∀ j, Disc.Residue p (σ j).1.val ≃ₐ[F] E j)
      (x : ∀ j, RationalPoint (structureMap (E j) p)),
      (∀ j a, f a j = e j (a (σ j))) ∧
      (∀ j, (x j).val ≫ projection (E j) p =
        Spec.map (CommRingCat.ofHom (e j).toRingEquiv.toRingHom) ≫
          Disc.embed p (σ j).1.val) ∧
      ∑ j, norm (E j) p (sectionCycle (structureMap (E j) p) (x j).val (x j).property) = c := by
  obtain ⟨σ,e,he⟩ := match_field_factors f
  let a (j : J) := Disc.embed p (σ j).1.val
  have ha (j : J) : a j ≫ p = toBase F _ := Disc.embed_over p _
  let t (j : J) := Spec.map (CommRingCat.ofHom (e j).toRingEquiv.toRingHom) ≫ a j
  have ht (j : J) : t j ≫ p = toBase F _ := by
    rw [show t j = _ from rfl,Category.assoc,ha,spec_equiv]
  let x (j : J) : RationalPoint (structureMap (E j) p) :=
    ⟨liftPoint p (t j) (ht j), CategoryTheory.Limits.pullback.lift_snd _ _ _⟩
  refine ⟨σ,e,x,he,fun _ => CategoryTheory.Limits.pullback.lift_fst _ _ _,?_⟩
  refine Eq.trans ?_ ((σ.sum_comp (fun i => point i.1.val)).trans (point_sum_of_effective hc))
  apply Finset.sum_congr rfl
  intro j _
  refine (norm_liftPoint p (t j) (ht j)).trans ?_
  refine (fieldCycle_equiv p (a j) (ha j) (e j)).trans ?_
  exact fieldCycle_residue p (σ j).1.val

open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.BrauerFibreTrace Brauer

/-- At each place the sum of the corestrictions of evaluations is
evaluation on the prescribed cycle. This formula applies to any tuple
with the pushforward identity, including the tuple just constructed. -/
theorem sum_corestrictions [CharZero F] (x : ∀ j, RationalPoint (structureMap (E j) p))
    {c : ZeroCycle Y}
    (h : ∑ j, ZeroCycle.norm (E j) p
      (sectionCycle (structureMap (E j) p) (x j).val (x j).property) = c)
    (b : Br Y) :
    ∑ j, fieldTransfer (algebraMap F (E j)) (RingHom.finite_algebraMap.mpr inferInstance)
      (brauerPullback ((x j).val ≫ projection (E j) p) b) = eval p c b := by
  have he := congrArg ((eval p).flip b) h
  rw [map_sum] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro j _
  letI : CharZero (E j) := charZero_of_injective_ringHom (algebraMap F (E j)).injective
  letI := LocallyOfFiniteType.jacobsonSpace (structureMap (E j) p)
  haveI : LocallyOfFiniteType ((x j).val ≫ structureMap (E j) p) := by
    rw [(x j).property]
    infer_instance
  letI := locallyOfFiniteType_of_comp (x j).val (structureMap (E j) p)
  refine Eq.trans ?_ (eval_norm p _ b).symm
  rw [brauerPullback_comp,AddMonoidHom.comp_apply]
  exact congrArg (fieldTransfer (algebraMap F (E j))
    (RingHom.finite_algebraMap.mpr inferInstance))
    (eval_section (structureMap (E j) p) (x j).val (x j).property _).symm

end
end ConjectureE.Transfer
