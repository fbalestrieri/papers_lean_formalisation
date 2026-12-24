import ConjectureE.GeometricCohomology.GraphCharts
import ConjectureE.GeometricCohomology.SmoothGraph
import ConjectureE.GeometricCohomology.ExceptionalProduct

/-! # The global graph on the complement of the common zero subscheme -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "G" => projGrading k n
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {i : D ⟶ X} {Q : Fin (r+1) → MvPolynomial (Fin (n+1)) k}

namespace ProjectiveGraph
variable (A : ProjectiveGraph j p Q)

theorem some_section (hj : j ≫ projectiveStructure k n = p)
    (hi : ZeroScheme i j p Q) (hQ : ∀ l, (Q l).IsHomogeneous d)
    (hd : 0 < d) {x : X} (hx : x ∉ Set.range i) :
    ∃ l, x ∈ domain j (Q l) := by
  by_contra! h
  let a := X.fromSpecResidueField x
  let z := IsLocalRing.closedPoint (X.residueField x)
  obtain ⟨c,hc⟩ := sp_surjective (a ≫ p)
  obtain ⟨v,l,hl,he⟩ := exists_coordinates c (a ≫ j) (by rw [Category.assoc,hj]; exact hc.symm)
  have hz : a z = x := Scheme.fromSpecResidueField_apply _ _
  apply hx
  have H : Factors i a := by
    apply (hi _ a c c v l hl hc.symm he).mpr
    intro b
    have H' : z ∉ (a ≫ j) ⁻¹ᵁ Proj.basicOpen G (Q b) := by
      change a z ∉ domain j (Q b)
      rw [hz]
      exact h b
    rw [he,affinePoint_homogeneous c v l hl hd (hQ b),PrimeSpectrum.mem_basicOpen,not_not] at H'
    exact (Ideal.mem_bot.mp (by simpa only [z,IsLocalRing.closedPoint,
      IsLocalRing.maximalIdeal_eq_bot] using H'))
  exact H.range ⟨z,hz⟩

theorem iso_away [IsAffineHom j] (hj : j ≫ projectiveStructure k n = p)
    (hi : ZeroScheme i j p Q) (hQ : ∀ l, (Q l).IsHomogeneous d) (hd : 0 < d)
    {w : Y ⟶ A.Z} {q : Y ⟶ T} {v : T ⟶ X}
    (sq : IsPullback w q A.β v) (hv : ∀ t, v t ∉ Set.range i) : IsIso q := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := .isomorphisms _) (f := q)
  intro t
  obtain ⟨l,hl⟩ := some_section hj hi hQ hd (hv t)
  obtain ⟨a,hs⟩ := A.ratio_open hj hQ hd l
  let U := v ⁻¹ᵁ domain j (Q l)
  have he : Set.range (U.ι ≫ v) ⊆ Set.range (domain j (Q l)).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact x.property
  exact ⟨U,hl,iso_over_chart hs ((isPullback_morphismRestrict q U).flip.paste_horiz sq)
    (IsOpenImmersion.lift_fac _ (U.ι ≫ v) he)⟩

def outside (i : D ⟶ X) [IsClosedImmersion i] : X.Opens :=
  ⟨(Set.range i)ᶜ,i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem graph_section [IsAffineHom j] [IsClosedImmersion i]
    (hj : j ≫ projectiveStructure k n = p) (hi : ZeroScheme i j p Q)
    (hQ : ∀ l, (Q l).IsHomogeneous d) (hd : 0 < d) :
    ∃ w : (outside i : Scheme.{0}) ⟶ A.Z, IsPullback w (𝟙 _) A.β (outside i).ι := by
  let U := outside i
  let q := A.β ∣_ U
  have sq := (isPullback_morphismRestrict A.β U).flip
  haveI : IsIso q := A.iso_away hj hi hQ hd sq (fun t => t.property)
  have he : IsPullback (inv q) (𝟙 _) q (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [IsIso.inv_hom_id,Category.id_comp]⟩
  have hs := he.paste_horiz sq
  rw [Category.id_comp] at hs
  exact ⟨_,hs⟩

theorem projective_dimension (k : Type) [Field k] (r : ℕ) :
    SmoothOfRelativeDimension r (projectiveStructure k r) := by
  rw [dimAt_iff]
  intro z
  obtain ⟨l,h⟩ := parameter_cover k z
  exact ⟨_,_,parameterChart_open k l,h,by rw [parameterChart_over]; exact parameter_dimension k r⟩

/-- The projective equation scheme is the scheme-theoretic closure
of the graph of ratios on the entire complement of the centre. -/
theorem graph_closure [Infinite k] [IsClosedImmersion i] [IsAffineHom j]
    [hp : SmoothOfRelativeDimension (m+r+1) p]
    [hs : SmoothOfRelativeDimension m (i ≫ p)]
    (hj : j ≫ projectiveStructure k n = p) (hi : ZeroScheme i j p Q)
    (hQ : ∀ l, (Q l).IsHomogeneous d) (hd : 0 < d) :
    ∃ w : (outside i : Scheme.{0}) ⟶ A.Z, IsOpenImmersion w ∧
      IsSchemeTheoreticallyDominant w ∧ IsPullback w (𝟙 _) A.β (outside i).ι ∧
      w ≫ A.β = (outside i).ι ∧ (w ≫ A.u).ker = A.u.ker := by
  obtain ⟨w,sq⟩ := A.graph_section hj hi hQ hd
  obtain ⟨b,hb,hf⟩ := A.exceptional hi hQ
  haveI : IsClosedImmersion b :=
    MorphismProperty.of_isPullback hb.flip (inferInstanceAs (IsClosedImmersion i))
  haveI : IsOpenImmersion w :=
    MorphismProperty.of_isPullback sq.flip (inferInstanceAs (IsOpenImmersion (outside i).ι))
  haveI := projective_dimension k r
  let f := A.f ≫ projectiveStructure k r
  haveI : SmoothOfRelativeDimension (m+r+1) f := by
    rw [show m+r+1 = m+1+r by omega]
    exact A.smooth_total (m := m) hj hi hQ hd
  haveI : SmoothOfRelativeDimension m (parameterMap (i ≫ p) r) :=
    dimension_on_pullback (IsPullback.of_hasPullback (i ≫ p) (projectiveStructure k r)) hs
  haveI : SmoothOfRelativeDimension (m+r) (b ≫ f) := by
    rw [show f = _ from rfl,← Category.assoc,hf]
    exact smoothOfRelativeDimension_comp m r _ _
  haveI : IsDominant w := by
    rw [isDominant_iff]
    apply (smaller_closed (m := m+r) (l := b) f).mono
    intro z hz
    have h : A.β z ∈ outside i := by
      rintro ⟨t,ht⟩
      obtain ⟨s,hs,_⟩ := Scheme.exists_preimage_of_isPullback hb z t ht.symm
      exact hz ⟨s,hs⟩
    obtain ⟨y,hy,_⟩ := Scheme.exists_preimage_of_isPullback sq z ⟨_,h⟩ rfl
    exact ⟨y,hy⟩
  haveI := SmoothOfRelativeDimension.smooth (m+r+1) f
  haveI := PowerFree.geometric_reduced f
  haveI := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f
  haveI := IsSchemeTheoreticallyDominant.of_isDominant w
  exact ⟨w,inferInstance,inferInstance,sq,sq.w.trans (Category.id_comp _),
    by rw [Scheme.Hom.ker_comp,w.ker_eq_bot,Scheme.IdealSheafData.map_bot]⟩

end ProjectiveGraph

end
end ConjectureE.GeometricCohomology
