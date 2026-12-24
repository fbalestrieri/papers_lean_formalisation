import ConjectureE.Adelic.ArithmeticPlaces

/-! # The finite-support form of the arithmetic exact sequence -/

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ConjectureEGeometry.EtaleBrauer
open ClassFieldTheory.Brauer hiding Place
namespace ConjectureE.Adelic
open ZeroCycle Lifting SheafLift SheafLift.FieldCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Arithmetic
variable {k : Type} [Field k] [NumberField k]

open scoped DirectSum Classical

section Direct

variable {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    (I : ∀ i, M i →+ QModZ)

theorem supported (x : ⨁ i, M i) :
    Function.support (fun i => I i (x i)) ⊆ (x.support : Set ι) := by
  intro i hi
  change I i (x i) ≠ 0 at hi
  exact DFinsupp.mem_support_iff.mpr fun h => hi (by rw [h,map_zero])

theorem sum_invariants (x : ⨁ i, M i) :
    ∑ᶠ i, I i (x i) = DirectSum.toAddMonoid I x := by
  rw [finsum_eq_sum_of_support_subset _ (supported I x)]
  conv_rhs => rw [← DirectSum.sum_support_of x, map_sum]
  simp_rw [DirectSum.toAddMonoid_of]

theorem realize_invariants {f : ι → QModZ} (hf : Function.HasFiniteSupport f)
    (h : ∀ i, f i ∈ (I i).range) (hs : ∑ᶠ i, f i = 0) :
    ∃ x : ⨁ i, M i, x ∈ (DirectSum.toAddMonoid I).ker ∧ ∀ i, I i (x i) = f i := by
  choose a ha using fun i => AddMonoidHom.mem_range.mp (h i)
  let S := (show (Function.support f).Finite from hf).toFinset
  let x : ⨁ i, M i := DFinsupp.mk S (fun i => a i.val)
  have he (i : ι) : I i (x i) = f i := by
    dsimp only [x]
    rw [DFinsupp.mk_apply]
    split_ifs with hi
    · exact ha i
    · rw [map_zero]
      exact (Function.notMem_support.mp (fun h => hi (by simpa only [S, Set.Finite.mem_toFinset] using h))).symm
  refine ⟨x,AddMonoidHom.mem_ker.mpr ?_,he⟩
  rw [← sum_invariants]
  simp_rw [he]
  exact hs

end Direct

abbrev LocalBr (w : Index k) := ClassFieldTheory.Brauer.Br (Completion w)

variable (I : ∀ w : Index k, LocalBr w →+ QModZ)
    (loc : ClassFieldTheory.Brauer.Br k →+ (⨁ w : Index k, LocalBr w))
    (coord : ∀ b w, loc b w = ClassFieldTheory.Brauer.restrict (inclusion w) b)

/-- Local invariants on the real, complex and finite fields of the Chow pairing. -/
def invariants : LocalInvariants k := fun v => (I (index v)).comp (atPlace v)

include coord in
theorem field_value (a : Brauer.FieldBr k) (v : Place k) :
    fieldInvariant (invariants I) v a = I (index v) (loc (toContinuous k a) (index v)) := by
  rw [coord,← atPlace_pull]
  rfl

include coord in
/-- Transfer a direct-sum exact sequence on completions to the finite-support
form used for the degree and parity maps on modified local Chow groups. -/
theorem of_directSum {X : Scheme.{0}} (p : X ⟶ Spec (.of k)) [IsProper p]
    (hin : Function.Injective (toContinuous k))
    (sep : ∀ w, Function.Injective (I w))
    (fin : ∀ w, Function.Surjective (I (.inl w)))
    (real : ∀ (w : InfinitePlace k), w.IsReal → ∀ t : QModZ, (2 : ℕ) • t = 0 →
      t ∈ (I (.inr w)).range)
    (hloc : Function.Injective loc)
    (hex : loc.range = (DirectSum.toAddMonoid I).ker) :
    FieldSequence (degrees p) (fieldInvariant (invariants I)) where
  separate := by
    intro v hf hr
    cases v
    · exact hr
    · exact hf
    · exact hf
  support a := by
    simp_rw [field_value I loc coord]
    have h : Function.HasFiniteSupport
        (fun w => I w (loc (toContinuous k a) w)) :=
      (DFinsupp.support (loc (toContinuous k a))).finite_toSet.subset (supported I (loc (toContinuous k a)))
    exact Function.HasFiniteSupport.comp_of_injective (indexEquiv k).injective h
  injective a ha := by
    apply hin
    rw [map_zero]
    apply hloc
    rw [map_zero]
    apply DFinsupp.ext
    intro w
    apply sep w
    rw [DFinsupp.zero_apply,map_zero]
    have h := ha (place w)
    rw [field_value I loc coord,index_place] at h
    exact h
  reciprocity a := by
    have h : loc (toContinuous k a) ∈ (DirectSum.toAddMonoid I).ker := by
      rw [← hex]
      exact ⟨_,rfl⟩
    refine (finsum_eq_of_bijective (indexEquiv k) (indexEquiv k).bijective
      (g := fun w => I w (loc (toContinuous k a) w)) (field_value I loc coord a)).trans ?_
    exact (sum_invariants I _).trans (AddMonoidHom.mem_ker.mp h)
  exact f hf hr hc hs := by
    let g : Index k → QModZ := fun w => f (place w)
    have hg : Function.HasFiniteSupport g :=
      Function.HasFiniteSupport.comp_of_injective (indexEquiv k).symm.injective hf
    have hsum : ∑ᶠ w, g w = 0 := (finsum_comp_equiv (indexEquiv k).symm (f := f)).trans hs
    have lift (w : Index k) : g w ∈ (I w).range := by
      cases w with
      | inl v => exact fin v _
      | inr v =>
        by_cases hv : v.IsReal
        · exact real v hv _ (hr (place (.inr v)) (by
            change (place (.inr v)).isReal
            simp [place,hv,Place.isReal]))
        · have hz : g (.inr v) = 0 := hc (place (.inr v)) (by
            change ¬ (place (.inr v)).isFin
            simp [place,hv,Place.isFin]) (by
            change ¬ (place (.inr v)).isReal
            simp [place,hv,Place.isReal])
          rw [hz]
          exact zero_mem _
    obtain ⟨x,hx,he⟩ := realize_invariants I hg lift hsum
    rw [← hex] at hx
    obtain ⟨y,rfl⟩ := hx
    obtain ⟨a,rfl⟩ := toContinuous_surjective k y
    refine ⟨a,fun v => ?_⟩
    rw [field_value I loc coord,he]
    exact congrArg f (place_index v)

end Arithmetic
end
end ConjectureE.Adelic
