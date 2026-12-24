import ConjectureE.Hypersurface.ProjectiveCut
import ConjectureE.ProjectiveSpace.ProjectiveBaseChange
import ConjectureE.SmoothDimension.SmoothFieldDimension

/-! # Specializing hypersurface equations and testing geometric integrality -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hypersurface
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "G" => projGrading k n
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension

variable {u : Y ⟶ X} {j : X ⟶ Proj (projGrading k n)}
    {p : X ⟶ Spec (.of R)} {F : MvPolynomial (Fin (n+1)) R}

theorem eval_map (f : R →+* A) (v : Fin (n+1) → B) (g : A →+* B) (F : Poly R) :
    eval₂Hom g v (MvPolynomial.map f F) = eval₂Hom (g.comp f) v F :=
  eval₂_map f v g F

theorem factors_coordinates [Mono u] (j : X ⟶ Proj G) {a : S ⟶ X}
    (h : ∀ (A : Type) [CommRing A] (x : Spec (.of A) ⟶ S) (c : k →+* A)
      (v : Fin (n+1) → A) (i : Fin (n+1)) (hi : v i = 1),
      x ≫ a ≫ j = affinePoint c v i hi → Factors u (x ≫ a)) : Factors u a := by
  obtain ⟨C,hC⟩ := coordinate_cover (a ≫ j)
  apply factors_cover C.openCover
  intro t
  obtain ⟨c,v,i,hi,he⟩ := hC t
  exact h _ (C.f t) c v i hi he

namespace Cut

theorem base_change (hu : Cut u j p F)
    {w : V ⟶ Y} {a : V ⟶ T} {b : T ⟶ X} (sq : IsPullback w a u b)
    {q : T ⟶ Spec (.of B)} (r : R →+* B) (he : b ≫ p = q ≫ sp r)
    {K : Type} [Field K] {l : T ⟶ Proj (projGrading K n)}
    (hm : Matches (b ≫ j) (l ≫ projectiveStructure K n) l) :
    Cut a l q (MvPolynomial.map r F) := by
  intro A _ x t c v i hi hx hl
  obtain ⟨z,hz⟩ := sp_surjective (x ≫ (b ≫ j) ≫ projectiveStructure k n)
  have hc : (x ≫ b) ≫ p = sp (t.comp r) := by
    rw [Category.assoc,he,← Category.assoc,hx,sp_comp]
  have hv := hm.reverse A x c z v i hi hl hz.symm
  rw [← Category.assoc] at hv
  rw [eval_map]
  exact Equation.base_change sq (hu A _ _ _ _ i hi hc hv)

theorem change_parameters (hu : Cut u j p F)
    {w : V ⟶ Y} {a : V ⟶ T} {b : T ⟶ X} (sq : IsPullback w a u b)
    {q : T ⟶ Spec (.of B)} (r : R →+* B) (he : b ≫ p = q ≫ sp r) :
    Cut a (b ≫ j) q (MvPolynomial.map r F) := by
  intro A _ x t c v i hi hx hl
  have hc : (x ≫ b) ≫ p = sp (t.comp r) := by
    rw [Category.assoc,he,← Category.assoc,hx,sp_comp]
  rw [← Category.assoc] at hl
  rw [eval_map]
  exact Equation.base_change sq (hu A _ _ _ _ i hi hc hl)

theorem compare [Mono u] (hu : Cut u j p F)
    {a : V ⟶ T} [Mono a] {b : T ⟶ X} (ha : Cut a (b ≫ j) (b ≫ p) F) :
    ∃ w, IsPullback w a u b := by
  apply square_of_factors
  intro A x
  constructor
  · intro hx
    apply factors_coordinates j
    intro B _ y c v i hi h
    obtain ⟨r,hr⟩ := sp_surjective (y ≫ x ≫ b ≫ p)
    rw [Category.assoc] at h
    have H := hx.comp y
    rw [(ha B (y ≫ x) r c v i hi (by rw [Category.assoc,hr])
      (by rw [Category.assoc,h])).factors] at H
    exact (hu B (y ≫ x ≫ b) r c v i hi (by simp only [Category.assoc,hr])
      (by simp only [Category.assoc,h])).factors.mpr H
  · intro hx
    apply factors_coordinates (b ≫ j)
    intro B _ y c v i hi h
    obtain ⟨r,hr⟩ := sp_surjective (y ≫ x ≫ b ≫ p)
    have H := hx.comp y
    rw [(hu B (y ≫ x ≫ b) r c v i hi (by simp only [Category.assoc,hr])
      (by simp only [Category.assoc,h])).factors] at H
    exact (ha B (y ≫ x) r c v i hi (by rw [Category.assoc,hr])
      (by rw [Category.assoc,h])).factors.mpr H

theorem map_coefficients {q : X ⟶ Spec (.of B)}
    {r : R →+* B} (h : Cut u j q (MvPolynomial.map r F)) (he : p = q ≫ sp r) :
    Cut u j p F := by
  intro A _ x t c v i hi hx hj
  obtain ⟨z,hz⟩ := sp_surjective (x ≫ q)
  have he' : z.comp r = t := by
    apply sp_inj
    rw [← sp_comp,hz,Category.assoc,← he,hx]
  have H := h A x z c v i hi hz.symm hj
  rwa [eval_map,he'] at H

theorem range [Mono u] {p : X ⟶ Spec (.of k)} {f : Poly k} (h : Cut u j p f)
    (hj : j ≫ projectiveStructure k n = p) (hf : f.IsHomogeneous d) (hd : 0 < d) :
    Set.range u = locus j f := by
  ext x
  let a := X.fromSpecResidueField x
  let z := IsLocalRing.closedPoint (X.residueField x)
  obtain ⟨c,hc⟩ := sp_surjective (a ≫ p)
  obtain ⟨v,i,hi,he⟩ := exists_coordinates c (a ≫ j) (by rw [Category.assoc,hj]; exact hc.symm)
  have H := h _ a c c v i hi hc.symm he
  have ha : a z = x := Scheme.fromSpecResidueField_apply _ _
  rw [mem_locus,← ha]
  refine (H.range_iff z).trans ?_
  change eval₂Hom c v f ∈ z.asIdeal ↔ z ∉ (a ≫ j) ⁻¹ᵁ Proj.basicOpen G f
  rw [he,affinePoint_homogeneous _ _ _ _ hd hf,PrimeSpectrum.mem_basicOpen,not_not]

end Cut

/-- Embeddings after base change to field-valued parameters retaining
the original projective coordinates. -/
def FibreEmbedding {S : Scheme.{0}} (p : X ⟶ S) (j : X ⟶ Proj G) : Prop :=
  ∀ (L : Type) [Field L] (t : Spec (.of L) ⟶ S),
    ∃ i : pullback p t ⟶ Proj (projGrading L n), IsClosedImmersion i ∧
      i ≫ projectiveStructure L n = pullback.snd p t ∧
      Matches (pullback.fst p t ≫ j) (i ≫ projectiveStructure L n) i

theorem FibreEmbedding.of_field {p : X ⟶ Spec (.of k)} [IsClosedImmersion j]
    (hj : j ≫ projectiveStructure k n = p) : FibreEmbedding p j := by
  intro L _ b
  obtain ⟨i,hi,he,_,hm⟩ := embedding_extension b p j hj
  exact ⟨i,hi,he,he.symm ▸ hm⟩

theorem Cut.integral (h : Cut u j p F) [IsClosedImmersion u]
    (hj : FibreEmbedding p j) [GeometricallyIntegral p]
    {m : ℕ} [SmoothOfRelativeDimension m p] (hm : 2 ≤ m)
    [Smooth (u ≫ p)] [QuasiCompact (u ≫ p)] (hF : F.IsHomogeneous d) (hd : 0 < d) :
    GeometricallyIntegral (u ≫ p) := by
  apply geometric_of_sections p u
  · intro L _ _ t
    rw [fibre_dimension (n := m)]
    exact_mod_cast hm
  intro L _ _ t
  obtain ⟨i,hi,he,hm⟩ := hj L t
  let r := (Spec.preimage t).hom
  have hr : pullback.fst p t ≫ p = pullback.snd p t ≫ sp r := by
    rw [pullback.condition,show sp r = t from Spec.map_preimage t]
  have hu := h.base_change (over_square u p t) r hr hm
  refine ⟨n,i,d,_,hi,hF.map r,hd,?_⟩
  rw [← over_range]
  exact hu.range he (hF.map r) hd

theorem FibreEmbedding.comp {p : X ⟶ S} (h : FibreEmbedding p j)
    (u : Y ⟶ X) [IsClosedImmersion u] : FibreEmbedding (u ≫ p) (u ≫ j) := by
  intro L _ t
  obtain ⟨i,hi,he,hm⟩ := h L t
  refine ⟨overMap u p t ≫ i,inferInstance,?_,?_⟩
  · rw [Category.assoc,he,overMap,pullback.lift_snd]
  · have H := hm.comp (overMap u p t)
    rw [← Category.assoc,← (over_square u p t).w,Category.assoc] at H
    rw [Category.assoc (overMap u p t) i]
    exact H

theorem FibreEmbedding.pull {p : X ⟶ S} (h : FibreEmbedding p j)
    {q : Y ⟶ T} {v : Y ⟶ X} {g : T ⟶ S} (sq : IsPullback v q p g) :
    FibreEmbedding q (v ≫ j) := by
  intro L _ t
  obtain ⟨i,hi,he,hm⟩ := h L (t ≫ g)
  have s := (IsPullback.of_hasPullback q t).paste_horiz sq
  refine ⟨s.isoPullback.hom ≫ i,inferInstance,?_,?_⟩
  · rw [Category.assoc,he,s.isoPullback_hom_snd]
  · have H := hm.comp s.isoPullback.hom
    rw [← Category.assoc,s.isoPullback_hom_fst,Category.assoc] at H
    rw [Category.assoc s.isoPullback.hom i]
    exact H

end
end ConjectureE.Hypersurface
