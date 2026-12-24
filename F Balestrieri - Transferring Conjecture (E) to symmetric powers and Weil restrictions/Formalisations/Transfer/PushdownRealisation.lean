import Transfer.PushdownPoints
import Transfer.BrauerDescent

/-! # The adelic realization of Proposition 3.2

An arbitrary annihilating modulus for the chosen representatives works.
The cycles at the required places are literal sums of pushforwards, with
no intermediate quotient by rational equivalence. The proof isolates
precisely the surjectivity direction of Lemma 2.4.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ZeroCycles.Localization
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels SheafLift
open CompletionFactors Pushdown
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000

attribute [local instance] Weil.rightFactor Pushdown.rightScalars

variable {F : Type} [Field F] [NumberField F] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of F)) [IsProper p]

/-- The surjectivity direction of Lemma 2.4. -/
def DisjointPrimary (P : Finset ℕ) : Prop :=
  ∃ M : Level F, ∀ (L : Type) [Field L] [Algebra F L] [Module.Finite F L],
    IsField (M ⊗[F] L) → ∀ c : ModuloConstants (structureMap L p),
      Primary P c → ∃ a : ModuloConstants p, Primary P a ∧ restrictModulo p L a = c

/-- The two conclusions of Proposition 3.2 together. The tensor factors
index the places above v by `CompletionFactors.places`. The point equality
uses the specified isomorphism with each actual completion of L. -/
def PrescribedAdelicPoints (P : Finset ℕ) (S : Set (Place F)) (d : ℤ)
    (z : ∀ v, ZeroCycle (localScheme p v)) (y : ClosedPoint X) (N : ℕ+) : Prop :=
  ∃ (T : Finset (Place F)) (q : ℕ) (L : Type)
      (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
      (x : ∀ v, FactorPoints p L v) (t : Points (structureMap L p)),
    S ⊆ T ∧ N.val ∣ q ∧ (Module.finrank F L : ℤ) = d + q * degree p (point y) ∧
    (∀ v ∈ T, factorCycle p L v (x v) ∈ effective _ ∧
      degree (Adelic.over p v) (factorCycle p L v (x v)) = (Module.finrank F L : ℤ) ∧
      ∃ w, factorCycle p L v (x v) - z v = N.val • w) ∧
    (∀ v j, t (places F L ⟨v,j⟩) = along (structureMap L p) (fieldEquiv L v j)
        (untranspose p L v.FieldAt (FactorField F v.FieldAt L j) (x v j))) ∧
    PrimaryOrthogonal (structureMap L p) P t

/-- Proposition 3.2 from the surjectivity direction of Lemma 2.4, for
any prescribed finite set covering the primary quotient. -/
theorem proposition_3_2_of_surjectivity (hp : Variety p)
    (P : Finset ℕ) (surj : DisjointPrimary p P)
    (S : Set (Place F)) (hS : S.Finite)
    {d : ℤ} {z : ∀ v, ZeroCycle (localScheme p v)} (hz : OrthogonalCycles p d z)
    (y : ClosedPoint X) (A : Set (Br X)) (hA : A.Finite)
    (cover : ∀ a : ModuloConstants p, Primary P a → ∃ b ∈ A, modConstants p b = a)
    (N : ℕ+) (kill : ∀ b ∈ A, N.val • b = 0) :
    PrescribedAdelicPoints p P S d z y N := by
  obtain ⟨M,hm⟩ := surj
  haveI : NumberField M := NumberField.of_module_finite F M
  obtain ⟨T,q,L,hL,hNF,hAL,x,hsub,_,hq,hr,hdis,hc,hsum⟩ :=
    proposition_3_2_tensor p hp M S hS hz y A hA N kill
  obtain ⟨t,ht,he⟩ := adelic_of_factor_points p L x
  refine ⟨T,q,L,hL,hNF,hAL,x,t,hsub,hq,hr,hc,ht,?_⟩
  intro b hb
  have hb' : Primary P (modConstants (structureMap L p) b) := by
    obtain ⟨r,hr'⟩ := hb
    exact ⟨r,by rw [← map_nsmul,hr',map_zero]⟩
  obtain ⟨a,ha,ha'⟩ := hm L hdis _ hb'
  obtain ⟨c,hc,hc'⟩ := cover a ha
  have hv : Variety (structureMap L p) := ProjectiveSpace.variety_extension p hp (toBase F L)
  rw [← hc',restrictModulo_mk] at ha'
  exact (point_pairing_modulo _ hv t ha'.symm).trans ((he c).trans (hsum c hc))

end
end ConjectureE.Transfer
