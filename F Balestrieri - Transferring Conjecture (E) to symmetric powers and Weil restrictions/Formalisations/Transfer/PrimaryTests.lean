import Transfer.DegreeOne

/-! # Finite simultaneous Brauer tests for Propositions 3.2 and 3.4

When the Brauer group modulo constants is finite, choose primary lifts
of its primary classes and a common multiple of their orders and the
prescribed modulus. By reciprocity the pairing with an adelic point
is independent of the chosen lifts.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000

variable {F : Type} [Field F] {X : Scheme.{0}} (p : X ⟶ space F)

/-- Lift a primary class through the quotient, retaining primary order.
The periods are taken modulo the order of one arbitrarily chosen lift. -/
theorem lift_primary (P : Finset ℕ) (x : ModuloConstants p) (hx : Primary P x) :
    ∃ b : Br X, Primary P b ∧ modConstants p b = x := by
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (Br₀ p) x
  obtain ⟨r,hr⟩ := hx
  let d := P.prod id ^ r
  have hd : d • modConstants p b = 0 := hr
  have he := (Brauer.torsion b).addOrderOf_pos
  obtain ⟨i,j,hij,eq⟩ := (Set.finite_Iio (addOrderOf b)).exists_lt_map_eq_of_forall_mem
    (f := fun m : ℕ => d^m % addOrderOf b) (fun _ => Nat.mod_lt _ he)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_lt hij
  refine ⟨b - d^(t+1) • b,⟨r*i,?_⟩,?_⟩
  · rw [pow_mul,nsmul_sub,← mul_smul,← pow_add]
    exact sub_eq_zero.mpr (nsmul_eq_nsmul_iff_modEq.mpr eq)
  rw [map_sub,map_nsmul,pow_succ,mul_smul,hd,smul_zero,sub_zero]
  rfl

/-- A finite transversal of the primary quotient, with representatives
in the primary subgroup of the actual Brauer group. -/
theorem primary_representatives [Finite (ModuloConstants p)] (P : Finset ℕ) :
    ∃ A : Set (Br X), A.Finite ∧ (∀ b ∈ A, Primary P b) ∧
      ∀ x : ModuloConstants p, Primary P x → ∃ b ∈ A, modConstants p b = x := by
  choose b hb hb' using fun x : {x : ModuloConstants p // Primary P x} =>
    lift_primary p P x.val x.property
  refine ⟨Set.range b,Set.finite_range b,?_,fun x hx => ⟨b ⟨x,hx⟩,⟨_,rfl⟩,hb' _⟩⟩
  rintro _ ⟨x,rfl⟩
  exact hb x

/-- A common positive multiple of a prescribed modulus and all the
orders of a finite collection of actual Brauer classes. -/
theorem common_modulus (A : Set (Br X)) (hA : A.Finite) (n : ℕ+) :
    ∃ N : ℕ+, n ∣ N ∧ ∀ b ∈ A, N.val • b = 0 := by
  classical
  let d := hA.toFinset.prod addOrderOf
  have hd : 0 < d := Finset.prod_pos fun b _ => (Brauer.torsion b).addOrderOf_pos
  refine ⟨n * ⟨d,hd⟩,dvd_mul_right _ _,fun b hb => ?_⟩
  have h : addOrderOf b ∣ d := Finset.dvd_prod_of_mem _ (hA.mem_toFinset.mpr hb)
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_of_dvd_right h n.val)

variable [NumberField F]

/-- Reciprocity makes evaluation on an adelic point depend only on the
Brauer class modulo constants. -/
theorem point_pairing_modulo [IsProper p] (hp : Variety p) (t : Points p)
    {a b : Br X} (h : modConstants p a = modConstants p b) :
    completedBrauerManin p (residues (targets p t)) a =
      completedBrauerManin p (residues (targets p t)) b := by
  haveI := hp.nonempty p
  have h' : a - b ∈ Br₀ p := QuotientAddGroup.eq_iff_sub_mem.mp h
  have hdeg : (degrees p).Common (targets p t) :=
    ⟨1,fun v => (targets_lifts p t v).1,fun v => (targets_lifts p t v).2⟩
  have hz := (lemma_2_2 p _).mpr ((degrees p).commonHat_residues hdeg) (a-b) h'
  rwa [map_sub,sub_eq_zero] at hz

end
end ConjectureE.Transfer
