import ConjectureE.Disc.FieldLift
import ConjectureE.Disc.ArcFamily

/-! # Avoiding a prescribed finite set of points on the generic fibre -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped PowerSeries
namespace ConjectureE.Disc
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] seriesScalars finite free genericAlgebra genericSeriesScalars genericFieldScalars
  genericFinite genericPushout

variable {F L : Type} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    {X : Scheme.{0}} (p : X ⟶ Spec (.of F)) (u : Spec (.of L) ⟶ X)

omit [Module.Finite F L] in
theorem finite_maps_at [LocallyOfFiniteType p] (x : ClosedPoint X) :
    {w : Spec (.of L) ⟶ X | w ≫ p = base F L ∧ w (IsLocalRing.closedPoint L) = x.val}.Finite := by
  letI : Algebra F (X.residueField x.val) := (residueMap p x.val).toAlgebra
  haveI : Module.Finite F (X.residueField x.val) := residueMap_finite p x
  refine (Set.finite_range (fun ψ : (X.residueField x.val) →ₐ[F] L =>
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ X.fromSpecResidueField x.val)).subset ?_
  rintro w ⟨hw,hx⟩
  obtain ⟨φ,hφ⟩ := factor_at w _ hx
  have eq := congrArg Spec.preimage
    (show Spec.map φ ≫ X.fromSpecResidueField x.val ≫ p = base F L by
      rw [← Category.assoc,hφ,hw])
  rw [Spec.preimage_comp,Spec.preimage_map,base,Spec.preimage_map] at eq
  exact ⟨{ φ.hom with
    commutes' := fun b => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) b }, hφ⟩

theorem avoid [CharZero F] [Smooth p] [IsSeparated p]
    [AlgebraicGeometry.IsIntegral X] [Nontrivial X] [IsClosedImmersion u]
    (hu : u ≫ p = base F L) (Z : Finset (ClosedPoint (extended (Generic F) p))) :
    ∃ a : Arc p u, a.genericPoint ∉ Z := by
  haveI : CharZero L := Algebra.charZero_of_charZero F L
  obtain ⟨a,ha⟩ := arcs p u hu
  let S (x : ClosedPoint (extended (Generic F) p)) :=
    {w : Spec (.of (Generic L)) ⟶ extended (Generic F) p |
      w ≫ structureMap (Generic F) p = base (Generic F) (Generic L) ∧
        w (IsLocalRing.closedPoint (Generic L)) = x.val}
  have h : (⋃ x ∈ (Z : Set _), S x).Finite :=
    Z.finite_toSet.biUnion fun x _ => finite_maps_at (structureMap _ p) x
  obtain ⟨c,hc⟩ := (h.preimage ha.injOn).exists_notMem
  exact ⟨a c, fun hmem => hc (Set.mem_iUnion₂.mpr
    ⟨(a c).genericPoint,hmem,(a c).generic_snd,rfl⟩)⟩

end
end ConjectureE.Disc
