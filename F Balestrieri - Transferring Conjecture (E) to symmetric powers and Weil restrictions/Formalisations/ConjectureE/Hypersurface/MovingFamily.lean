import ConjectureE.Hypersurface.MarkedBertini
import ConjectureE.Core.RationalPointCentre

/-! # Families of sections with a constant point and a moving point -/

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

open ZeroCycle
open RationalPoint (centre)
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {K : Type} [Field K] {D : Scheme.{0}} {i : D ⟶ X}
    {b : Spec (.of K) ⟶ X} {o : RationalPoint p}

/-- The parameter space is an affine open of X around b. The two
sections of q have images the constant point o and the open immersion.
Over b the fibre is the scalar extension of the specified D. -/
structure Moving (j : X ⟶ Proj G) (o : RationalPoint p)
    (b : Spec (.of K) ⟶ X) (i : D ⟶ X) (m : ℕ) where
  R : CommRingCat.{0}
  v : Spec R ⟶ X
  [open_v : IsOpenImmersion v]
  e : Spec (.of K) ⟶ Spec R
  base : e ≫ v = b
  avoid : centre o ∉ Set.range v
  Y : Scheme.{0}
  q : Y ⟶ Spec R
  [proper : IsProper q]
  [smooth : SmoothOfRelativeDimension m q]
  [integral : GeometricallyIntegral q]
  f : Y ⟶ X
  «over» : f ≫ p = q ≫ v ≫ p
  [aff : IsAffineHom (f ≫ j)]
  emb : FibreEmbedding q (f ≫ j)
  inj : ∀ {T : Scheme.{0}} {a a' : T ⟶ Y}, a ≫ q = a' ≫ q → a ≫ f = a' ≫ f → a = a'
  s : Spec R ⟶ Y
  t : Spec R ⟶ Y
  fixed_base : s ≫ q = 𝟙 _
  moving_base : t ≫ q = 𝟙 _
  fixed : s ≫ f = v ≫ p ≫ o.val
  moving : t ≫ f = v
  S : Scheme.{0}
  g : S ⟶ D
  d : S ⟶ Spec (.of K)
  a : S ⟶ Y
  original : IsPullback g d (i ≫ p) (b ≫ p)
  special : IsPullback a d q e
  agrees : a ≫ f = g ≫ i

attribute [instance] Moving.open_v Moving.proper Moving.smooth Moving.integral Moving.aff

namespace Moving

variable (H : Moving j o b i m)

theorem through_base : b (IsLocalRing.closedPoint K) ∈ Set.range H.v :=
  ⟨H.e (IsLocalRing.closedPoint K),congrArg (fun w => w (IsLocalRing.closedPoint K)) H.base⟩

def shrink (B : CommRingCat.{0}) (l : Spec B ⟶ Spec H.R) [IsOpenImmersion l]
    (e : Spec (.of K) ⟶ Spec B) (he : e ≫ l = H.e) :
    Moving j o b i m := by
  let f := pullback.fst H.q l
  let q := pullback.snd H.q l
  have sq := IsPullback.of_hasPullback H.q l
  let s := pullback.lift (f := H.q) (g := l) (l ≫ H.s) (𝟙 _) (by rw [Category.assoc,H.fixed_base,Category.id_comp,
    Category.comp_id])
  let t := pullback.lift (f := H.q) (g := l) (l ≫ H.t) (𝟙 _) (by rw [Category.assoc,H.moving_base,Category.id_comp,
    Category.comp_id])
  have hs : IsPullback H.a H.d H.q (e ≫ l) := he.symm ▸ H.special
  let a := pullback.lift (f := H.q) (g := l) H.a (H.d ≫ e) (by rw [Category.assoc,he,H.special.w])
  have hA : IsPullback a H.d q e := by
    have H' : IsPullback (a ≫ f) H.d H.q (e ≫ l) := by
      rw [show a ≫ f = H.a from pullback.lift_fst ..]
      exact hs
    exact H'.of_right (pullback.lift_snd ..) sq
  haveI : IsAffineHom f :=
    MorphismProperty.pullback_fst H.q l (inferInstanceAs (IsAffineHom l))
  let U : Moving j o b i m := {
    R := B
    v := l ≫ H.v
    e := e
    base := by rw [← Category.assoc,he,H.base]
    avoid := fun ⟨z,hz⟩ => H.avoid ⟨l z,hz⟩
    Y := _
    q := q
    smooth := dimension_on_pullback sq H.smooth
    f := f ≫ H.f
    «over» := by rw [Category.assoc,H.over,← Category.assoc,sq.w,Category.assoc,Category.assoc]
    aff := by rw [Category.assoc]; infer_instance
    emb := by rw [Category.assoc]; exact H.emb.pull sq
    inj := by
      intro T x y e₁ e₂
      apply pullback.hom_ext _ e₁
      apply H.inj
      · rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc,
          ← Category.assoc,e₁]
      · rwa [Category.assoc,Category.assoc]
    s := s
    t := t
    fixed_base := pullback.lift_snd ..
    moving_base := pullback.lift_snd ..
    fixed := by
      rw [← Category.assoc,show s ≫ f = _ from pullback.lift_fst ..,
        Category.assoc,H.fixed,Category.assoc]
    moving := by
      rw [← Category.assoc,show t ≫ f = _ from pullback.lift_fst ..,Category.assoc,H.moving]
    S := H.S
    g := H.g
    d := H.d
    a := a
    original := H.original
    special := hA
    agrees := by rw [← Category.assoc,show a ≫ f = _ from pullback.lift_fst ..,H.agrees] }
  exact U

end Moving

theorem closed_centre [IsSeparated p] (o : RationalPoint p) : IsClosed {centre o} := by
  haveI : IsClosedImmersion (o.val ≫ p) := by rw [o.property]; infer_instance
  letI := IsClosedImmersion.of_comp o.val p
  have he : Set.range o.val = {centre o} := by
    ext x
    exact ⟨fun ⟨y,h⟩ => h.symm.trans (congrArg o.val (Subsingleton.elim _ _)),
      fun h => ⟨_,(Set.mem_singleton_iff.mp h).symm⟩⟩
  rw [← he]
  exact o.val.isClosedMap.isClosed_range

theorem field_open_lift {f : Y ⟶ X} [IsOpenImmersion f]
    (h : b (IsLocalRing.closedPoint K) ∈ Set.range f) : ∃ e, e ≫ f = b := by
  have hr : Set.range b ⊆ Set.range f := by
    rintro _ ⟨x,rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint K)]
  exact ⟨_,IsOpenImmersion.lift_fac _ _ hr⟩

namespace Moving

theorem initial [IsProper p] [hp : SmoothOfRelativeDimension m p]
    [GeometricallyIntegral p] [IsClosedImmersion j]
    (hj : j ≫ projectiveStructure k n = p) (hne : b (IsLocalRing.closedPoint K) ≠ centre o) :
    Nonempty (Moving j o b (𝟙 X) m) := by
  let U : X.Opens := ⟨{centre o}ᶜ,(closed_centre o).isOpen_compl⟩
  let x : U := ⟨_,hne⟩
  obtain ⟨R,l,hl,z,hz⟩ := Scheme.exists_Spec_apply_eq (X := U.toScheme) x
  let v := l ≫ U.ι
  obtain ⟨e,he⟩ := field_open_lift (b := b) (f := v) ⟨z,congrArg U.ι hz⟩
  let f := pullback.fst p (v ≫ p)
  let q := pullback.snd p (v ≫ p)
  have sq := IsPullback.of_hasPullback p (v ≫ p)
  let S := pullback p (b ≫ p)
  let g := pullback.fst p (b ≫ p)
  let d := pullback.snd p (b ≫ p)
  have orig := IsPullback.of_hasPullback p (b ≫ p)
  let a := pullback.lift (f := p) (g := v ≫ p) g (d ≫ e)
    (by rw [Category.assoc,← Category.assoc e,he]; exact orig.w)
  have spec : IsPullback a d q e := by
    have H' : IsPullback (a ≫ f) d p (e ≫ v ≫ p) := by
      rw [show a ≫ f = g from pullback.lift_fst ..,← Category.assoc,he]
      exact orig
    exact H'.of_right (pullback.lift_snd ..) sq
  haveI : IsAffineHom f :=
    MorphismProperty.pullback_fst p (v ≫ p) (inferInstanceAs (IsAffineHom (v ≫ p)))
  exact ⟨{
    R := R
    v := v
    e := e
    base := he
    avoid := by
      rintro ⟨z,h⟩
      exact (l z).property (Set.mem_singleton_iff.mpr h)
    Y := _
    q := q
    smooth := dimension_on_pullback sq hp
    f := f
    «over» := sq.w
    emb := (FibreEmbedding.of_field hj).pull sq
    inj := fun h e => pullback.hom_ext e h
    s := pullback.lift (v ≫ p ≫ o.val) (𝟙 _) (by
      simp only [Category.assoc,o.property,Category.comp_id,Category.id_comp])
    t := pullback.lift v (𝟙 _) (by rw [Category.id_comp])
    fixed_base := pullback.lift_snd ..
    moving_base := pullback.lift_snd ..
    fixed := pullback.lift_fst ..
    moving := pullback.lift_fst ..
    S := S
    g := g
    d := d
    a := a
    original := by rw [Category.id_comp]; exact orig
    special := spec
    agrees := by rw [Category.comp_id]; exact pullback.lift_fst .. }⟩

end Moving

theorem principal_neighbourhood (e : Spec (.of K) ⟶ Spec (.of R)) {r : R}
    (hr : r ∉ (e (IsLocalRing.closedPoint K)).asIdeal) :
    ∃ (B : CommRingCat.{0}) (l : Spec B ⟶ Spec (.of R)) (e' : Spec (.of K) ⟶ Spec B),
      IsOpenImmersion l ∧ e' ≫ l = e ∧ (∀ t, l t ∈ PrimeSpectrum.basicOpen r) ∧
        IsUnit ((Spec.preimage l).hom r) := by
  let A := Localization.Away r
  let l := sp (algebraMap R A)
  have he : Set.range l = (↑(PrimeSpectrum.basicOpen r) : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range A r
  obtain ⟨e',h⟩ := field_open_lift (b := e) (f := l) (by rw [he]; exact hr)
  refine ⟨.of A,l,e',inferInstance,h,fun t => ?_,?_⟩
  · exact (eq_iff_iff.mp congr(l t ∈ $he)).mp ⟨t,rfl⟩
  · dsimp only [l,sp]
    rw [Spec.preimage_map]
    exact IsLocalization.Away.algebraMap_isUnit r

end
end ConjectureE.Hypersurface
