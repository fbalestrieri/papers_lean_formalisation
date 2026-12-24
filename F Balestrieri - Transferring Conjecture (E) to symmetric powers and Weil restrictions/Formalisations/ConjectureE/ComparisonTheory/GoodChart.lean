import ConjectureE.ComparisonTheory.RingChart

/-! # Producing a curve bundle from any affine étale coordinate -/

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

theorem poly_iso [IsAffine B] {p : B ⟶ space k} {a : S ⟶ B} {v : S ⟶ space k[X]}
    (H : IsPullback a v p (line k)) :
    ∃ e : S ≅ space (Polynomial Γ(B,⊤)),
      e.hom ≫ spec (algebraMap (Γ(B,⊤)) (Polynomial Γ(B,⊤))) = a ≫ B.isoSpec.hom := by
  let R := Γ(B,⊤)
  let q := B.isoSpec.inv ≫ p
  letI : Algebra k R := (Spec.preimage q).hom.toAlgebra
  have H' : IsPullback (a ≫ B.isoSpec.hom) v q (line k) :=
    H.of_iso (Iso.refl _) B.isoSpec (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [q]) (by simp)
  have ht : IsPullback (spec (algebraMap R R[X])) (spec (algebraMap k[X] R[X])) q (line k) := by
    have e : spec (algebraMap k R) = q := Spec.map_preimage _
    rw [← e]
    exact isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isPushout k R k[X] R[X])
  exact ⟨H'.isoIsPullback _ _ ht,H'.isoIsPullback_hom_fst ..⟩

theorem good_chart [CharZero k] [IsAffine B] [IsIntegral B] [IsLocallyNoetherian B]
    [Nonempty X] [IsAffine X] {p : B ⟶ space k} {a : S ⟶ B} {v : S ⟶ space k[X]}
    (H : IsPullback a v p (line k)) (t : X ⟶ S) [Etale t] :
    Nonempty (Chart p (t ≫ a)) := by
  let R := Γ(B,⊤)
  let q := B.isoSpec.inv ≫ p
  haveI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian
    (X := B) ⟨⊤,isAffineOpen_top _⟩
  haveI : CharZero R := charZero_of_injective_ringHom (Spec.preimage q).hom.injective
  obtain ⟨e,he⟩ := poly_iso H
  obtain ⟨C⟩ := ring_chart q (t ≫ e.hom)
  have eq : C.l ≫ t ≫ a = C.g ≫ C.i ≫ B.isoSpec.inv := by
    have qh : e.hom ≫ spec (algebraMap (Γ(B,⊤)) (Polynomial Γ(B,⊤))) ≫ B.isoSpec.inv = a := by
      rw [← Category.assoc,he,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    simpa only [Category.assoc,qh] using congrArg (fun j => j ≫ B.isoSpec.inv) C.eq
  refine ⟨{ T := C.T, i := C.i ≫ B.isoSpec.inv, Y := C.Y, l := C.l, g := C.g, eq := eq,
            curve := ?_ }⟩
  simpa only [Category.assoc] using C.curve

end
end ConjectureE.ComparisonTheory.Curves
