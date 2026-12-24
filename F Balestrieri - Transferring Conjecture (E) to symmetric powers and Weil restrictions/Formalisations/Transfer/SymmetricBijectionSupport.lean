import Transfer.SymmetricMapMarked
import Transfer.WeilGeometric

/-! # The geometric support of a reduced configuration cycle -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer.Configuration
open GeometricModels ZeroCycle SheafLift Symmetric.Atlas
open FreeAbelianGroup (coeff)
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 520000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra MarkedCycleFibre.algebra
  MarkedCycleFibre.finite MarkedCycleFibre.closed
variable {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    {m : ℕ} {X : Scheme.{0}}

/-- A reduced effective cycle has exactly one copy of each point
on its support. -/
theorem reduced_coeff (Z : Finset (ClosedPoint X)) (x : ClosedPoint X) [DecidableEq (ClosedPoint X)] :
    coeff x (reduced Z) = if x ∈ Z then 1 else 0 := by
  rw [reduced,map_sum]
  simp only [coeff_point,Finset.sum_ite_eq']

theorem reduced_injective : Function.Injective (reduced (X := X)) := by
  classical
  intro Z Z' h
  ext x
  have he := congrArg (coeff x) h
  rw [reduced_coeff,reduced_coeff] at he
  split_ifs at he <;> simp_all

section
variable {F : Type} [Field F] {s : X ⟶ space F} [LocallyOfFiniteType s]
    {A : Type*} (G : Weil.GeometricPoints s A)

/-- A reduced cycle of degree m is supported at exactly m geometric
points, counted without multiplicity. -/
theorem support_card (Z : Finset (ClosedPoint X)) :
    (Nat.card {a // G.proj a ∈ Z} : ℤ) = degree s (reduced Z) := by
  classical
  let S : Set A := {a | G.proj a ∈ Z}
  have eq : Function.support (fun a => coeff (G.proj a) (reduced Z)) = S := by
    ext a
    simp [S,Function.mem_support,reduced_coeff]
  have hS : S.Finite := eq ▸ G.finite_support (reduced Z)
  rw [← G.sum_coeff,finsum_eq_sum_of_support_subset_of_finite _ eq.le hS]
  have h (a : A) (ha : a ∈ hS.toFinset) : G.proj a ∈ Z := hS.mem_toFinset.mp ha
  rw [Finset.sum_congr rfl (fun a ha => (reduced_coeff Z (G.proj a)).trans (if_pos (h a ha))),
    Finset.sum_const,nsmul_eq_mul,mul_one,← Set.ncard_eq_toFinset_card S hS]
  rfl
end

variable {σ : Type} {p : X ⟶ space k} [IsProper p]
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    {l : Fin m}
local notation "ε" => (∅ : Set (Equiv.Perm (Fin m)))
local notation "P" => globalQuotient p (i := i) ε
local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "C" => configurationStructure p (i := i) (Fin m)
local notation "R" => unordered p (i := i) (Fin m)
local notation "Ω" => AlgebraicClosure K
local notation "ρ"  => toBase K Ω
local notation "G" => Weil.geometric (structureMap K p) Ω

omit [CharZero k] [CharZero K] in
/-- Every presentation of a marked fibre has degree m. -/
theorem marked_degree {u : space K ⟶ (W).toScheme} {Z : Finset (ClosedPoint (extended K p))}
    (B : MarkedCycleFibre p (i := i) K m l u Z) :
    degree (structureMap K p) (reduced Z) = m := by
  obtain ⟨hfin,het⟩ := globalConfiguration_finite_etale p (i := i) l
  obtain ⟨b,hb,_⟩ := B.exists_marked_cartesian
  have he : PrincipalDegree.fibreCycle K B.ring B.immersion = reduced Z := B.cycle_eq
  rw [← he,degree_eq_degree]
  refine (PrincipalDegree.degree_fibreCycle K B.ring B.immersion (structureMap K p) B.immersion_over).trans ?_
  rw [Disc.FiniteChart.field_rank (A := B.ring) hb]
  exact congrArg Nat.cast ((globalConfiguration_finrank p l _).trans (Fintype.card_fin m))

/-- The ordered labels give a numbering of the geometric support of the
marked cycle, with both the field and the evaluation maps fixed. -/
theorem geometric_labels {u : space K ⟶ (W).toScheme} {Z : Finset (ClosedPoint (extended K p))}
    (B : MarkedCycleFibre p (i := i) K m l u Z)
    (z : space Ω ⟶ P) (hz : z ≫ R = ρ ≫ u ≫ (W).ι)
    (hi : Function.Injective (fun j => z ≫ entry p j)) :
    ∃ e : Fin m ≃ {a // (G).proj a ∈ Z},
      ∀ j, (e j).val.val ≫ ZeroCycle.projection K p = z ≫ entry p j := by
  classical
  have H (j) : ∃ a : {a // (G).proj a ∈ Z},
      a.val.val ≫ ZeroCycle.projection K p = z ≫ entry p j := by
    obtain ⟨w,hw,hv⟩ := SymmetricMap.marking B ρ z hz j
    let a : Weil.Points (structureMap K p) Ω := ⟨w ≫ B.immersion,(Category.assoc ..).trans hw⟩
    obtain ⟨x,hx,h⟩ := SymmetricMap.fibre_support K B.immersion (w (IsLocalRing.closedPoint Ω))
    have he : x = (G).proj a := Subtype.ext hx
    have hc : PrincipalDegree.fibreCycle K B.ring B.immersion = reduced Z := B.cycle_eq
    rw [hc,reduced_coeff,he] at h
    have ha : (G).proj a ∈ Z := by
      by_contra hn
      rw [if_neg hn] at h
      exact lt_irrefl _ h
    exact ⟨⟨a,ha⟩,(Category.assoc ..).trans hv⟩
  choose f hf using H
  have hinj : Function.Injective f := by
    intro j j' he
    apply hi
    dsimp only
    rw [← hf,← hf,he]
  have hcard : Nat.card {a // (G).proj a ∈ Z} = m := by
    exact_mod_cast (support_card G Z).trans (marked_degree B)
  haveI : Finite {a // (G).proj a ∈ Z} := (Nat.card_pos_iff.mp
    (hcard.symm ▸ (Nat.zero_lt_of_lt l.isLt))).2
  exact ⟨Equiv.ofBijective f (hinj.bijective_of_nat_card_le (by rw [hcard,Nat.card_fin])),hf⟩

end
end ConjectureE.Transfer.Configuration
