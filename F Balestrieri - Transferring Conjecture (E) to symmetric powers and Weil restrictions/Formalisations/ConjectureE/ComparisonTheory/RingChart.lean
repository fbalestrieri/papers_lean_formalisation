import ConjectureE.ComparisonTheory.OpenLineChange
import ConjectureE.ComparisonTheory.MissingPoints

/-! # Good relative curve charts on the generic part of an étale map to a line -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.ComparisonTheory.Curves
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}}
    {A R C : Type} [CommRing A] [CommRing R] [CommRing C] {k : Type} [Field k]
open TopologicalSpace
open Polynomial
attribute [local instance] Polynomial.algebra

theorem meets [IrreducibleSpace B] [Nonempty X] [Nonempty Y]
    (f : X ⟶ B) (g : Y ⟶ B) [Smooth f] [Smooth g] :
    Nonempty ↥(pullback f g) := by
  obtain ⟨_,⟨a,rfl⟩,v,hv⟩ :=
    (f.isOpenMap.isOpen_range.dense (Set.range_nonempty f)).inter_open_nonempty
      _ g.isOpenMap.isOpen_range (Set.range_nonempty g)
  obtain ⟨z,_⟩ := Scheme.Pullback.exists_preimage_pullback v a hv
  exact ⟨z⟩

/-- A nonempty open subfamily, allowing a simultaneous shrinking of the base. -/
structure Chart (p : B ⟶ space k) (f : X ⟶ B) where
  T : Scheme.{0}
  [aff : IsAffine T]
  [nonempty : Nonempty T]
  i : T ⟶ B
  [openBase : IsOpenImmersion i]
  Y : Scheme.{0}
  [affine : IsAffine Y]
  [inhabited : Nonempty Y]
  l : Y ⟶ X
  [openTotal : IsOpenImmersion l]
  g : Y ⟶ T
  eq : l ≫ f = g ≫ i
  curve : OpenLine (i ≫ p) g

attribute [instance] Chart.aff Chart.nonempty Chart.openBase Chart.affine Chart.inhabited
  Chart.openTotal

theorem poly_smooth (R : Type) [CommRing R] : Smooth (spec (algebraMap R R[X])) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom (algebraMap R R[X]))).mpr
    (RingHom.smooth_algebraMap.mpr (show Algebra.Smooth R R[X] from ⟨inferInstance,inferInstance⟩))

theorem ring_chart [IsDomain R] [CharZero R] [IsNoetherianRing R]
    [Nonempty X] [IsAffine X] (p : space R ⟶ space k)
    (t : X ⟶ space R[X]) [Etale t] :
    Nonempty (Chart p (t ≫ spec (algebraMap R R[X]))) := by
  haveI : IsIntegral (space R) := (affine_isIntegral_iff _).mpr inferInstance
  haveI : IsIntegral (space R[X]) := (affine_isIntegral_iff _).mpr inferInstance
  letI : Algebra k R := (Spec.preimage p).hom.toAlgebra
  let a := spec (algebraMap R R[X])
  let v := spec (algebraMap k[X] R[X])
  have ha : IsPullback a v p (line k) := by
    have e : spec (algebraMap k R) = p := Spec.map_preimage _
    rw [← e]
    exact isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isPushout k R k[X] R[X])
  obtain ⟨P,hP,hf⟩ := etale_finite t
  let j := spec (algebraMap R[X] (Localization.Away P))
  haveI : IsDomain (Localization.Away P) := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hP)
  haveI : Nonempty ↥(space (Localization.Away P)) := ⟨⟨⊥,inferInstance⟩⟩
  let w := pullback.snd t j
  haveI : IsFinite w := hf
  haveI := meets t j
  haveI := isAffine_of_isAffineHom w
  haveI : Smooth a := poly_smooth _
  obtain ⟨Z,z,_,hz,T,hT,ht,i,hi,_,_⟩ := missing_points hP
  let f := w ≫ j ≫ a
  haveI : Smooth f := inferInstanceAs (Smooth (w ≫ j ≫ a))
  haveI := meets f i
  haveI : IsAffineHom i := isAffineHom_of_isAffine i
  haveI := isAffine_of_isAffineHom (pullback.fst f i)
  obtain ⟨H⟩ := open_line_of_change ha (show i ≫ p = (i ≫ p) ≫ 𝟙 _ by simp)
    z j hz w (IsPullback.of_hasPullback f i)
  refine ⟨{ T := T, i := i, Y := pullback f i, l := pullback.fst f i ≫ pullback.fst t j,
            g := pullback.snd f i, eq := ?_, curve := H }⟩
  rw [Category.assoc,pullback.condition_assoc]
  exact pullback.condition

end
end ConjectureE.ComparisonTheory.Curves
