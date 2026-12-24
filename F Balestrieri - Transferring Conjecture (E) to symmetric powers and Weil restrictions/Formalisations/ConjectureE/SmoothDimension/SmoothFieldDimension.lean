import ConjectureE.Infinitesimal.EtaleTimes
import ConjectureE.SmoothDimension.RelativeDimension
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Dimension of a nonempty smooth scheme over an infinite field -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace
open ConjectureEGeometry
namespace ConjectureE.SmoothDimension
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {n : ℕ} {Y : Scheme.{0}}
local notation "Pol" => MvPolynomial (Fin n) k
local notation "Space" => Spec (CommRingCat.of (MvPolynomial (Fin n) k))

open MvPolynomial

variable (a : Fin n → k)

/-- Fix the first r coordinates of affine n-space. -/
def specialize (r : ℕ) : Pol →+* Pol :=
  eval₂Hom C (fun i => if i.val < r then C (a i) else X i)

def linearPrime (r : ℕ) : PrimeSpectrum Pol :=
  ⟨RingHom.ker (specialize a r),RingHom.ker_isPrime _⟩

theorem specialize_top : specialize a n = C.comp (eval a) := by
  apply ringHom_ext
  · intro r
    simp [specialize]
  · intro i
    simp [specialize]

theorem specialize_next (r : ℕ) :
    (specialize a (r+1)).comp (specialize a r) = specialize a (r+1) := by
  apply ringHom_ext
  · intro b
    simp [specialize]
  · intro i
    by_cases h : i.val < r
    · simp [specialize,h,h.le]
    · simp [specialize,h]

theorem linearPrime_step (r : ℕ) (h : r < n) :
    linearPrime a r ⤳ linearPrime a (r+1) ∧ linearPrime a r ≠ linearPrime a (r+1) := by
  rw [← PrimeSpectrum.le_iff_specializes]
  constructor
  · intro f hf
    change specialize a r f = 0 at hf
    change specialize a (r+1) f = 0
    rw [← specialize_next a r,RingHom.comp_apply,hf,map_zero]
  · intro he
    let i : Fin n := ⟨r,h⟩
    have H : X i - C (a i) ∈ (linearPrime a (r+1)).asIdeal := by
      change specialize a (r+1) _ = 0
      simp [specialize,i]
    rw [← he] at H
    change specialize a r _ = 0 at H
    have eq : X i - C (a i) = 0 := by simpa [specialize,i] using H
    have ne := congrArg (eval (fun _ => a i + 1)) eq
    simp at ne

theorem exists_linearPrime [Infinite k] (U : Set Space) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ a : Fin n → k, linearPrime a n ∈ U := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨_,⟨_,⟨g,rfl⟩,rfl⟩,hxg,hg⟩ :=
    (PrimeSpectrum.isBasis_basic_opens (R := Pol)).exists_subset_of_mem_open hx ho
  obtain ⟨a,ha⟩ : ∃ a, eval a g ≠ 0 := by
    by_contra! h
    exact hxg ((show g = 0 from MvPolynomial.funext fun v => by rw [h,map_zero]).symm ▸
      x.asIdeal.zero_mem)
  refine ⟨a,hg ?_⟩
  change ¬ specialize a n g = 0
  rw [specialize_top,RingHom.comp_apply]
  exact fun H => ha (C_injective _ _ (H.trans (map_zero _).symm))

section
attribute [local instance 10] specializationOrder

theorem dimension_at_linearPrime (p : Y ⟶ Space) [Flat p] (r : ℕ) (hr : r ≤ n)
    (y : Y) (hy : p y = linearPrime a r) : (r : ℕ∞) ≤ coheight y := by
  induction r generalizing y with
  | zero => simp
  | succ r ih =>
    obtain ⟨hs,hn⟩ := linearPrime_step a r hr
    obtain ⟨x,hx,he⟩ := Flat.generalizingMap p (hy.symm ▸ hs : linearPrime a r ⤳ p y)
    have hxy : y < x := lt_of_le_of_ne (Scheme.le_iff_specializes.mpr hx) fun e =>
      hn (he.symm.trans ((congrArg p e.symm).trans hy))
    rw [Nat.cast_succ]
    exact (add_le_add_left (ih (Nat.le_of_succ_le hr) x he) 1).trans (coheight_add_one_le hxy)

theorem etale_dimension [Infinite k] (p : Y ⟶ Space) [Etale p] [Nonempty Y] :
    topologicalKrullDim Y = n := by
  haveI := Infinitesimal.etale_quasiFinite p
  apply le_antisymm
  · refine (PrincipalBaseChange.dimension_le_of_quasiFinite p).trans ?_
    change topologicalKrullDim (PrimeSpectrum Pol) ≤ _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin]
  obtain ⟨a,y,hy⟩ := exists_linearPrime (Set.range p) p.isOpenMap.isOpen_range (Set.range_nonempty _)
  rw [topologicalKrullDim,krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  rw [← WithBot.coe_natCast]
  exact (WithBot.coe_mono (dimension_at_linearPrime a p n le_rfl y hy)).trans
    (coheight_le_krullDim y)

end

theorem field_chart [Infinite k] (p : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension n p]
    (y : Y) : ∃ (V : Scheme.{0}) (i : V ⟶ Y),
      IsOpenImmersion i ∧ y ∈ Set.range i ∧ topologicalKrullDim V = n := by
  obtain ⟨A,i,f,hi,⟨z,hz⟩,_,hf⟩ := standard_chart (n := n) p y
  obtain ⟨g,_,hg⟩ := hf.exists_etale_mvPolynomial
  haveI : Etale (Spec.map (CommRingCat.ofHom g)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hg
  haveI : Nonempty (Spec A) := ⟨z⟩
  exact ⟨_,i,hi,⟨z,hz⟩,etale_dimension (Spec.map (CommRingCat.ofHom g))⟩

theorem field_dimension [Infinite k] (p : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension n p]
    [Nonempty Y] : topologicalKrullDim Y = n := by
  apply le_antisymm
  · apply CorrespondenceCycles.dimension_le_of_charts
    intro y
    obtain ⟨V,i,hi,hy,h⟩ := field_chart (n := n) p y
    exact ⟨V,i,hi,hy,h.le⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨V,i,hi,_,h⟩ := field_chart (n := n) p y
  rw [← h]
  exact IsInducing.topologicalKrullDim_le i.isOpenEmbedding.isInducing

attribute [scoped instance] smoothOfRelativeDimension_isStableUnderBaseChange

theorem dimension_on_pullback {X S Z : Scheme.{0}} {p : Y ⟶ S} {q : X ⟶ S}
    {u : Z ⟶ Y} {v : Z ⟶ X} (sq : IsPullback u v p q)
    (h : SmoothOfRelativeDimension n p) : SmoothOfRelativeDimension n v :=
  MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) sq h

theorem fibre_dimension {S : Scheme.{0}} (p : Y ⟶ S) [SmoothOfRelativeDimension n p]
    [GeometricallyIntegral p] [Infinite k] (t : Spec (.of k) ⟶ S) :
    topologicalKrullDim (pullback p t : Scheme.{0}) = n := by
  haveI := pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := p)) k t
  haveI := dimension_on_pullback (.of_hasPullback p t) (show SmoothOfRelativeDimension n p from inferInstance)
  exact field_dimension (pullback.snd p t)

end
end ConjectureE.SmoothDimension
