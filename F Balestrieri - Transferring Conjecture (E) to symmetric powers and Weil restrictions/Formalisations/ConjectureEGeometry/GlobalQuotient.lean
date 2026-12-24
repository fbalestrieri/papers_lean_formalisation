import ConjectureEGeometry.ProjectiveAtlas
import ConjectureEGeometry.QuotientCharts

/-! # Gluing the permutation quotient of a projective variety

In each chart the coordinate ring is the fixed ring of the tensor power of
the ring of sections. Lifting a prime to the ordered tensor power identifies
chart membership with membership of every coordinate in the original open.
This proves the overlap condition used to construct the global scheme.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureEGeometry.ProjectiveQuotient
open AffineSymmetricPower SymmetricPowerCharts
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type u} [Field k] {X : Scheme.{u}}
variable (p : X ⟶ Spec (.of k)) {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The scalar map is the restriction to the chart of the given structure morphism. -/
def sections (U : ProjectiveChart i) : CommAlgCat k := by
  let c := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op
  letI : Algebra k Γ(X,U.val) := c.hom.toAlgebra
  exact CommAlgCat.of k Γ(X,U.val)

def restriction {U V : ProjectiveChart i} (h : U ≤ V) : sections p V →ₐ[k] sections p U where
  __ := (X.presheaf.map (homOfLE (show U.val ≤ V.val from h)).op).hom
  commutes' r := by
    change ((X.presheaf.map (homOfLE (show U.val ≤ V.val from h)).op).hom.comp
      ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE (le_top : V.val ≤ ⊤)).op).hom) r = _
    rw [← CommRingCat.hom_comp, Category.assoc, Category.assoc, ← X.presheaf.map_comp]
    rfl

theorem restriction_id (U : ProjectiveChart i) : restriction p (le_refl U) = AlgHom.id k _ := by
  ext a
  change (X.presheaf.map (𝟙 _)).hom a = a
  simp

theorem restriction_comp {U V W : ProjectiveChart i} (h : U ≤ V) (l : V ≤ W) :
    restriction p (h.trans l) = (restriction p h).comp (restriction p l) := by
  ext a
  change (X.presheaf.map _).hom a = ((X.presheaf.map _).hom.comp (X.presheaf.map _).hom) a
  rw [← CommRingCat.hom_comp, ← X.presheaf.map_comp]
  rfl

variable (H : Set (Equiv.Perm ι))
abbrev chartObj (U : ProjectiveChart i) : Scheme := Spec (.of (fixedChart k (sections p U) H))

def chartMap {U V : ProjectiveChart i} (h : U ≤ V) : chartObj p H U ⟶ chartObj p H V :=
  Spec.map (CommRingCat.ofHom (fixedMap H (restriction p h)).toRingHom)

def diagram : ProjectiveChart i ⥤ Scheme.{u} where
  obj := chartObj p H
  map f := chartMap p H (leOfHom f)
  map_id U := by
    dsimp only [chartMap]
    rw [show leOfHom (𝟙 U) = le_refl U from rfl, restriction_id, fixedMap_id]
    exact Spec.map_id _
  map_comp f g := by
    dsimp only [chartMap]
    rw [show leOfHom (f ≫ g) = (leOfHom f).trans (leOfHom g) from rfl,
      restriction_comp p (leOfHom f) (leOfHom g), fixedMap_comp]
    exact Spec.map_comp (CommRingCat.ofHom (fixedMap H (restriction p (leOfHom g))).toRingHom)
      (CommRingCat.ofHom (fixedMap H (restriction p (leOfHom f))).toRingHom)

variable [IsClosedImmersion i]
instance chartMap_open {U V : ProjectiveChart i} (h : U ≤ V) :
    IsOpenImmersion (chartMap p H h) := by
  obtain ⟨a, _, loc⟩ := chart_inclusion_localizes U V h
  let f := fixedMap H (restriction p h)
  letI := f.toRingHom.toAlgebra
  letI := fixedMap_localization H (restriction p h) (a : sections p V) loc
  exact IsOpenImmersion.of_isLocalization (S := fixedChart k (sections p U) H) (fixedDenom (k := k) H (a : sections p V))

instance diagram_open {U V : ProjectiveChart i} (f : U ⟶ V) :
    IsOpenImmersion ((diagram p H).map f) := chartMap_open p H (leOfHom f)

private def coordinatePoint (V : ProjectiveChart i) (b : PrimeSpectrum (ProductAlgebra k (sections p V) ι)) (j : ι) : X :=
  (chart_affine V).fromSpec (PrimeSpectrum.comap (coord k (sections p V) ι j).toRingHom b)

theorem chart_range_iff {U V : ProjectiveChart i} (h : U ≤ V)
    (b : PrimeSpectrum (ProductAlgebra k (sections p V) ι)) :
    PrimeSpectrum.comap (fixedChart k (sections p V) H).val.toRingHom b ∈ Set.range (chartMap p H h) ↔
      ∀ j, coordinatePoint p V b j ∈ U.val := by
  obtain ⟨a,ha,loc⟩ := chart_inclusion_localizes U V h
  let f := fixedMap H (restriction p h)
  letI := f.toRingHom.toAlgebra
  letI := fixedMap_localization H (restriction p h) (a : sections p V) loc
  have hr : Set.range (PrimeSpectrum.comap f.toRingHom) = (PrimeSpectrum.basicOpen (fixedDenom H (k := k) (A := sections p V) a) : Set (PrimeSpectrum (fixedChart k (sections p V) H))) :=
    PrimeSpectrum.localization_away_comap_range (fixedChart k (sections p U) H) _
  change _ ∈ Set.range (PrimeSpectrum.comap f.toRingHom) ↔ _
  rw [hr]
  refine (mem_denom_iff H b (a : sections p V)).trans ?_
  apply forall_congr'
  intro j
  rw [← ha]
  change _ ↔ PrimeSpectrum.comap _ b ∈ (chart_affine V).fromSpec ⁻¹ᵁ X.basicOpen a
  rw [(chart_affine V).fromSpec_preimage_basicOpen]
  rfl

instance diagram_locallyDirected : ((diagram p H (i := i)) ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro U V W fi fj x y eq
    let z := chartMap p H (leOfHom fi) x
    obtain ⟨b,hb⟩ := exists_ordered_prime H z
    have hu : ∀ j, coordinatePoint p W b j ∈ U.val :=
      (chart_range_iff p H (leOfHom fi) b).mp (hb ▸ ⟨x,rfl⟩)
    have hv : ∀ j, coordinatePoint p W b j ∈ V.val :=
      (chart_range_iff p H (leOfHom fj) b).mp (hb ▸ ⟨y,eq.symm⟩)
    let L := U ⊓ V
    let l : L ≤ W := inf_le_left.trans (leOfHom fi)
    obtain ⟨s,hs⟩ := (chart_range_iff p H l b).mpr (fun j => ⟨hu j,hv j⟩)
    refine ⟨L,homOfLE inf_le_left,homOfLE inf_le_right,s,?_,?_⟩
    · apply (chartMap p H (leOfHom fi)).isOpenEmbedding.injective
      exact (congrArg (fun f : chartObj p H L ⟶ chartObj p H W => f s)
        ((diagram p H).map_comp (homOfLE inf_le_left) fi).symm).trans (hs.trans hb)
    · apply (chartMap p H (leOfHom fj)).isOpenEmbedding.injective
      exact (congrArg (fun f : chartObj p H L ⟶ chartObj p H W => f s)
        ((diagram p H).map_comp (homOfLE inf_le_right) fj).symm).trans ((hs.trans hb).trans eq)

/-- The glued scheme for a fixed set of coordinate permutations. -/
def globalQuotient : Scheme.{u} := colimit (diagram p H (i := i))

abbrev chartInclusion (U : ProjectiveChart i) : chartObj p H U ⟶ globalQuotient p H (i := i) :=
  colimit.ι (diagram p H) U

instance chartInclusion_open (U : ProjectiveChart i) : IsOpenImmersion (chartInclusion p H U) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (diagram p H) U))

def chartCover : (globalQuotient p H (i := i)).OpenCover := Scheme.IsLocallyDirected.openCover (diagram p H)

end
end ConjectureEGeometry.ProjectiveQuotient
