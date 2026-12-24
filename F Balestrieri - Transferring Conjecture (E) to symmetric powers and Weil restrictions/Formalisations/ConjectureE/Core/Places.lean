import ConjectureE.Core.NormPush
import ConjectureE.Lifting.ConstantClasses
import ConjectureE.CH0.Index
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Number fields and modified local groups

At infinity, use the embeddings of mathlib's infinite places into the
real or complex numbers. The condition `RespectsRelations` expresses
compatibility of cycle localisation with rational equivalence.
-/

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
noncomputable section

namespace ConjectureE

variable {K : Type} [Field K] [NumberField K]

/-- The three kinds of places, keeping the real and complex embeddings
associated to mathlib's Archimedean places. -/
inductive Place (K : Type) [Field K] [NumberField K] where
  | finite (v : FinitePlace K)
  | real (v : InfinitePlace K) (h : v.IsReal)
  | complex (v : InfinitePlace K) (h : v.IsComplex)

namespace Place

theorem finite_nonempty : Nonempty (FinitePlace K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (𝓞 K)
  have hn := Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)
  exact ⟨FinitePlace.mk ⟨m, hm.isPrime, hn⟩⟩

/-- At infinity we use the isomorphic Archimedean field directly. -/
abbrev FieldAt : Place K → Type
  | finite v => v.maximalIdeal.adicCompletion K
  | real _ _ => ℝ
  | complex _ _ => ℂ

instance fieldAt : ∀ v : Place K, Field v.FieldAt
  | finite v => inferInstanceAs (Field (v.maximalIdeal.adicCompletion K))
  | real _ _ => inferInstanceAs (Field ℝ)
  | complex _ _ => inferInstanceAs (Field ℂ)

instance algebraAt : ∀ v : Place K, Algebra K v.FieldAt
  | finite v => inferInstanceAs (Algebra K (v.maximalIdeal.adicCompletion K))
  | real _ h => (InfinitePlace.embedding_of_isReal h).toAlgebra
  | complex v _ => v.embedding.toAlgebra

def isFin : Place K → Prop
  | finite _ => True
  | _ => False

def isReal : Place K → Prop
  | real _ _ => True
  | _ => False

end Place

namespace Adelic

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsProper p]

abbrev localScheme (v : Place K) := ZeroCycle.extended v.FieldAt p
abbrev over (v : Place K) := ZeroCycle.structureMap v.FieldAt p

/-- The product of local points over all places of a number field. -/
def Points := ∀ v : Place K,
  { x : Spec (.of v.FieldAt) ⟶ localScheme p v // x ≫ over p v = 𝟙 _ }

/-- The local Chow groups with the Archimedean modifications. -/
def Local : Place K → Type
  | .finite v => CH0 (over p (.finite v))
  | .real v h => CH0.RealModified (over p (.real v h))
  | .complex _ _ => CH0.ComplexModified

instance group : ∀ v, AddCommGroup (Local p v)
  | .finite v => inferInstanceAs (AddCommGroup (CH0 (over p (.finite v))))
  | .real v h => inferInstanceAs (AddCommGroup (CH0.RealModified (over p (.real v h))))
  | .complex _ _ => inferInstanceAs (AddCommGroup CH0.ComplexModified.{0})

def quotient : ∀ v, CH0 (over p v) →+ Local p v
  | .finite _ => AddMonoidHom.id _
  | .real v h => CH0.ModNorm.quotient ℂ (over p (.real v h))
  | .complex _ _ => 0

/-- Localise a zero-cycle and project to the modified local Chow group. -/
def cycleLoc (v : Place K) : ZeroCycle X →+ Local p v :=
  (quotient p v).comp ((CH0.mk (over p v)).comp (ZeroCycle.baseChange v.FieldAt p))

/-- Localisation descends to Chow classes when it kills rational equivalences. -/
def RespectsRelations : Prop := ∀ v, relations p ≤ (cycleLoc p v).ker

def loc (desc : RespectsRelations p) (v : Place K) : CH0 p →+ Local p v :=
  QuotientAddGroup.lift _ (cycleLoc p v) (desc v)

def deg : ∀ v : Place K, v.isFin → Local p v →+ ℤ
  | .finite v, _ => CH0.degree (over p (.finite v))
  | .real _ _, h => False.elim h
  | .complex _ _, h => False.elim h

def parity : ∀ v : Place K, v.isReal → Local p v →+ ModN ℤ 2
  | .real v hv, _ => CH0.RealModified.parity (over p (.real v hv))
  | .finite _, h => False.elim h
  | .complex _ _, h => False.elim h

def degrees : Lifting.Degrees (Local p) where
  fin := {v | v.isFin}
  real := {v | v.isReal}
  inhabited := ⟨.finite (Place.finite_nonempty (K := K)).some, trivial⟩
  deg := deg p
  parity := parity p

theorem degree_cycleLoc (v : Place K) (hv : v.isFin) (z : ZeroCycle X) :
    deg p v hv (cycleLoc p v z) = ZeroCycle.degree p z := by
  cases v with
  | finite v => exact ZeroCycle.degree_baseChange (Place.finite v).FieldAt p z
  | real | complex => exact False.elim hv

theorem reference [Nonempty X] : (degrees p).Reference := by
  obtain ⟨a, ha⟩ := CH0.exists_degree_index p
  obtain ⟨z, rfl⟩ := CH0.mk_surjective p a
  exact ⟨⟨CH0.index p, CH0.index_pos p⟩, fun v => cycleLoc p v z,
    fun v h => (degree_cycleLoc p v h z).trans ha⟩

/-- Local point classes in the modified groups. -/
def targets (t : Points p) (v : Place K) : Local p v :=
  let x := (t v).val
  letI := LocallyOfFiniteType.jacobsonSpace (over p v)
  haveI : LocallyOfFiniteType (x ≫ over p v) := by
    rw [show x ≫ over p v = 𝟙 _ from (t v).property]
    infer_instance
  letI := locallyOfFiniteType_of_comp x (over p v)
  quotient p v (CH0.mk (over p v) (ZeroCycle.ofFieldPoint x))

section Pairing

open Lifting

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  (torsion : ∀ b : B, IsOfFinAddOrder b)
  (inv : ∀ v, Local p v →+ B →+ QModZ)
  (support : ∀ b : B, {v | ∃ x, inv v x b ≠ 0}.Finite)
  (co : A →+ B)
  {I : Place K → A →+ QModZ}

/-- The exact prime criterion for the modified groups, conditional on the
arithmetic evaluation data and descent of cycle localisation. -/
theorem prime_criterion [Nonempty X] [Finite (B ⧸ co.range)]
    (desc : RespectsRelations p)
    (seq : FieldSequence (degrees p) I)
    (formula : ∀ v x d, (degrees p).Lifts v x d → ∀ a, inv v x (co a) = d • I v a)
    (recip : ∀ (z : ZeroCycle X) (b : B), ∑ᶠ v, inv v (cycleLoc p v z) b = 0) :
    Function.Exact (completedLoc (loc p desc)) (sumPairing torsion inv support) ↔
      ∀ l : ℕ, Nat.Prime l →
        Approx (Pi.addMonoidHom (loc p desc)) (orthogonal (sumPairing torsion inv support)) l := by
  apply exact_iff_prime_of_fieldSequence torsion inv support co seq formula (reference p)
  intro z b
  obtain ⟨z, rfl⟩ := CH0.mk_surjective p z
  exact recip z b

end Pairing
end Adelic
end ConjectureE
