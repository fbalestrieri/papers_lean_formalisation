import ConjectureE.SymmetricModels.DiscSquares

/-! # A smooth pointed formal arc with a parameter of order one -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open BrauerGeometry.Trace
open scoped PowerSeries
namespace Arcs
variable {F : Type} [Field F] [Algebra k F]

open PowerSeries

structure Based (p : X ⟶ space F) (x : space F ⟶ X) where
  R : CommRingCat
  j : Spec R ⟶ X
  [mono : Mono j]
  map : R →+* F⟦X⟧
  above : spec map ≫ j ≫ p = spec (algebraMap F F⟦X⟧)
  center : spec constantCoeff ≫ spec map ≫ j = x
  t : R
  coeff_one : coeff 1 (map t) = 1

attribute [instance] Based.mono

open Disc in
theorem in_chart (p : X ⟶ space F) (u : space F ⟶ X)
    [CharZero F] [Smooth p] [AlgebraicGeometry.IsIntegral X] [Nontrivial X]
    [IsClosedImmersion u] (hu : u ≫ p = Disc.base F F)
    {A : CommRingCat.{0}} (j : Spec A ⟶ X) [IsOpenImmersion j]
    (w : space F ⟶ Spec A) (hw : w ≫ j = u) : Nonempty (Based p u) := by
  haveI : Nonempty (Spec A) := ⟨w (IsLocalRing.closedPoint F)⟩
  haveI : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion j)
  letI : Algebra F A := (Spec.preimage (j ≫ p)).hom.toAlgebra
  haveI : Algebra.Smooth F A := by
    apply RingHom.smooth_algebraMap.mp
    change (Spec.preimage (j ≫ p)).hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := Spec.preimage (j ≫ p))).mp
    rw [Spec.map_preimage]
    infer_instance
  haveI := Algebra.FiniteType.isNoetherianRing F A
  haveI : IsClosedImmersion (w ≫ j) := by rw [hw]; infer_instance
  haveI := IsClosedImmersion.of_comp w j
  have eq := congrArg Spec.preimage
    (show w ≫ j ≫ p = base F F by rw [← Category.assoc,hw,hu])
  rw [Spec.preimage_comp,base,Spec.preimage_map] at eq
  let x : A →ₐ[F] F :=
    { (Spec.preimage w).hom with
      commutes' := fun b => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) b }
  have ne : ¬ Function.Injective x := by
    intro hi
    haveI : IsIso (Spec.preimage w) := (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨hi,spec_surjective w⟩
    haveI : IsIso w := by rw [← Spec.map_preimage w]; infer_instance
    apply not_open_point u
    rw [← hw]
    infer_instance
  obtain ⟨t⟩ := tangent x (spec_surjective w) ne
  obtain ⟨a,ha,ht⟩ := t.arc 1
  refine ⟨{ R := A, j := j, map := a.toRingHom, above := ?_, center := ?_,
             t := t.parameter, coeff_one := ht }⟩
  · rw [← Spec.map_preimage (j ≫ p),spec,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => a.commutes r))
  rw [← Category.assoc,← hw]
  apply congrArg (· ≫ j)
  rw [spec_comp, ← Spec.map_preimage w]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ha))

theorem based (p : X ⟶ space F) (u : space F ⟶ X)
    [CharZero F] [Smooth p] [AlgebraicGeometry.IsIntegral X] [Nontrivial X]
    [IsClosedImmersion u] (hu : u ≫ p = 𝟙 _) : Nonempty (Based p u) := by
  obtain ⟨A,j,hj,hx,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show u (IsLocalRing.closedPoint F) ∈ (⊤ : X.Opens) from trivial)
  have sub : Set.range u ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint F)]
    exact hx
  apply in_chart p u _ j (IsOpenImmersion.lift j u sub) (IsOpenImmersion.lift_fac _ _ _)
  rw [hu]
  change 𝟙 _ = Spec.map (CommRingCat.ofHom (RingHom.id F))
  exact (Spec.map_id _).symm

end Arcs
end
end ConjectureE.Symmetric
