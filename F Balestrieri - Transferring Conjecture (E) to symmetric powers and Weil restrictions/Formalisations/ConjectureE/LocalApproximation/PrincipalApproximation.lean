import ConjectureE.LocalApproximation.RationalPlaces
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Avoiding a closed parameter locus in weak approximation -/

open NumberField Topology
namespace ConjectureE.LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

theorem infinitely_many_places : Infinite (Place ℚ) := by
  let f : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Place ℚ :=
    fun p => .finite (FinitePlace.mk p)
  let e := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  haveI := Infinite.of_surjective _ e.surjective
  apply Infinite.of_injective f
  intro p q eq
  have he := congrArg FinitePlace.maximalIdeal (Place.finite.inj eq)
  simpa only [FinitePlace.maximalIdeal_mk] using he

variable {ι : Type*}

def localize (a : ι → ℚ) (v : Place ℚ) : ι → v.FieldAt := fun i => a i

def localEval (P : MvPolynomial ι ℚ) (v : Place ℚ) (a : ι → v.FieldAt) : v.FieldAt :=
  MvPolynomial.eval a (MvPolynomial.map (Rat.castHom v.FieldAt) P)

theorem localEval_rat (P : MvPolynomial ι ℚ) (v : Place ℚ) (a : ι → ℚ) :
    localEval P v (localize a v) = ((MvPolynomial.eval a P : ℚ) : v.FieldAt) :=
  (MvPolynomial.map_eval (Rat.castHom v.FieldAt) a P).symm

theorem localEval_continuous (P : MvPolynomial ι ℚ) (v : Place ℚ) :
    Continuous (localEval P v) := MvPolynomial.continuous_eval _

/-- An extra place imposes membership in the principal open. -/
theorem approximate_open (P : MvPolynomial ι ℚ) (a₀ : ι → ℚ)
    (good : MvPolynomial.eval a₀ P ≠ 0) (S : Set (Place ℚ)) (hS : S.Finite)
    (U : ∀ v : S, Set (ι → v.val.FieldAt))
    (op : ∀ v, IsOpen (U v)) (ne : ∀ v, (U v).Nonempty) :
    ∃ a : ι → ℚ, MvPolynomial.eval a P ≠ 0 ∧ ∀ v : S, localize a v.val ∈ U v := by
  classical
  haveI := infinitely_many_places
  obtain ⟨w,hw⟩ := hS.exists_notMem
  let T := insert w S
  let V (v : T) : Set (ι → v.val.FieldAt) :=
    if h : v.val ∈ S then U ⟨v.val,h⟩ else {a | localEval P v.val a ≠ 0}
  have opened (v : T) : IsOpen (V v) := by
    unfold V
    split
    · exact op _
    exact isOpen_ne_fun (localEval_continuous P _) continuous_const
  have inhabited (v : T) : (V v).Nonempty := by
    unfold V
    split
    · exact ne _
    refine ⟨localize a₀ v.val,?_⟩
    rw [Set.mem_setOf,localEval_rat]
    exact_mod_cast good
  obtain ⟨a,ha⟩ := approximate T (hS.insert w) V opened inhabited
  change ∀ v : T, localize a v.val ∈ V v at ha
  refine ⟨a,?_,fun v => ?_⟩
  · have H := ha ⟨w,Set.mem_insert _ _⟩
    simp only [V,dif_neg hw,Set.mem_setOf,localEval_rat] at H
    exact fun h => H (by rw [h,Rat.cast_zero])
  · simpa only [V,dif_pos v.property] using ha ⟨v.val,Set.mem_insert_of_mem _ v.property⟩

end
end ConjectureE.LocalApproximation
