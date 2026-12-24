import ConjectureE.GeometricCohomology.GraphDensity
import ConjectureE.PowerFree.ReducedPullback

/-! # The ratio chart is the scheme-theoretic closure of the graph -/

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

variable {g : MvPolynomial (Fin (n+1)) k}

variable {i : D ⟶ X}

theorem iso_over_chart {s : Z ⟶ X} {l : V ⟶ X} {a : V ⟶ Z}
    (hs : IsPullback a (𝟙 V) s l)
    {w : Y ⟶ Z} {q : Y ⟶ T} {v : T ⟶ X}
    (sq : IsPullback w q s v) {h : T ⟶ V} (he : h ≫ l = v) : IsIso q := by
  let c := hs.lift w (q ≫ h) (by rw [sq.w,Category.assoc,he])
  have hc : IsPullback c q (𝟙 V) h := IsPullback.of_right
    (by rw [show c ≫ a = w from hs.lift_fst ..,he]; exact sq)
    (hs.lift_snd ..) hs
  exact hc.isIso_snd_of_isIso

theorem Ratios.iso_away [Mono u] (H : Ratios u j g F)
    (hj : j ≫ projectiveStructure k n = p) (hd : 0 < d) (hg : g.IsHomogeneous d)
    {w : Y ⟶ Z} {q : Y ⟶ T} {v : T ⟶ X}
    (sq : IsPullback w q (ambient u) v) (hv : ∀ t, v t ∉ locus j g) : IsIso q := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := .isomorphisms _) (f := q)
  intro t
  obtain ⟨V,l,a,hl,hr,hs⟩ := H.open_chart hj hd hg (hv t)
  let U := v ⁻¹ᵁ l.opensRange
  have he : Set.range (U.ι ≫ v) ⊆ Set.range l := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  exact ⟨U,hr,iso_over_chart hs ((isPullback_morphismRestrict q U).flip.paste_horiz sq)
    (IsOpenImmersion.lift_fac l (U.ι ≫ v) he)⟩

abbrev domain (j : X ⟶ Proj G) (g : Poly k) := j ⁻¹ᵁ Proj.basicOpen G g

theorem Ratios.graph_section [Mono u] (H : Ratios u j g F)
    (hj : j ≫ projectiveStructure k n = p) (hd : 0 < d) (hg : g.IsHomogeneous d) :
    ∃ w : (domain j g : Scheme.{0}) ⟶ Z,
      IsPullback w (𝟙 _) (ambient u) (domain j g).ι := by
  let U := domain j g
  let q := ambient u ∣_ U
  have sq := (isPullback_morphismRestrict (ambient u) U).flip
  haveI : IsIso q := H.iso_away hj hd hg sq
    (fun t h => (mem_locus _ _).mp h t.property)
  have he : IsPullback (inv q) (𝟙 _) q (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [IsIso.inv_hom_id,Category.id_comp]⟩
  have hs := he.paste_horiz sq
  rw [Category.id_comp] at hs
  exact ⟨_,hs⟩

theorem Ratios.graph_dominant [Infinite k] [IsClosedImmersion i] [IsAffineHom j] [Mono u]
    [hp : SmoothOfRelativeDimension (m+r+1) p]
    [hs : SmoothOfRelativeDimension m (i ≫ p)]
    (H : Ratios u j g F) (hj : j ≫ projectiveStructure k n = p)
    (hi : ZeroScheme i j p (Fin.cons g F))
    (hg : g.IsHomogeneous d) (hF : ∀ l, (F l).IsHomogeneous d) (hd : 0 < d)
    {w : (domain j g : Scheme.{0}) ⟶ Z}
    (sq : IsPullback w (𝟙 _) (ambient u) (domain j g).ι) :
    IsSchemeTheoreticallyDominant w := by
  haveI := H.smooth_total (m := m) hj hi hg hF hd
  haveI := SmoothOfRelativeDimension.smooth (m+1+r) (projection u ≫ ground (Fin r) k)
  haveI := PowerFree.geometric_reduced (projection u ≫ ground (Fin r) k)
  haveI := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian
    (projection u ≫ ground (Fin r) k)
  haveI : IsDominant w := by
    rw [isDominant_iff]
    apply (H.graph_dense (m := m) hj hi hg hF hd).mono
    intro z hz
    have hm : ambient u z ∈ domain j g := not_not.mp (mt (mem_locus _ _).mpr hz)
    obtain ⟨t,ht,_⟩ := Scheme.exists_preimage_of_isPullback sq z ⟨_,hm⟩ rfl
    exact ⟨t,ht⟩
  exact IsSchemeTheoreticallyDominant.of_isDominant _

end
end ConjectureE.GeometricCohomology
