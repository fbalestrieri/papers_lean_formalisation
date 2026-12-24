import ConjectureE.SmoothDomain.TruncatedCoordinates
import ConjectureE.Core.ZeroCycle
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Local integrality of smooth schemes over an algebraically closed field -/

open AlgebraicGeometry CategoryTheory
namespace ConjectureE.SmoothDomain
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y : Scheme.{0}} {k : Type} [Field k] (p : X ⟶ Spec (.of k))

/-- The actual map from the ground field in the stalk, compatible with
the residue extension used in the definition of the degree. -/
def stalkScalar (x : X) : k →+* X.presheaf.stalk x :=
  (p.stalkMap x).hom.comp (StructureSheaf.toStalk k (p x)).hom

theorem scalar_residue (x : X) :
    (X.residue x).hom.comp (stalkScalar p x) = residueMap p x := by
  rw [residueMap,Scheme.fromSpecResidueField,Category.assoc,
    ← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq',
    Spec.preimage_comp,Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map,
    Spec.preimage_map,CommRingCat.hom_comp,CommRingCat.hom_comp]
  rfl

theorem scalar_smooth [Smooth p] (x : X) : (stalkScalar p x).FormallySmooth := by
  apply RingHom.FormallySmooth.comp
  · exact Algebra.FormallySmooth.of_isLocalization (R := k)
      (Rₘ := (Spec.structureSheaf k).presheaf.stalk (p x)) (p x).asIdeal.primeCompl
  · rw [← Scheme.Hom.mem_smoothLocus,Scheme.Hom.smoothLocus_eq_top]
    exact Set.mem_univ _

theorem scalar_essential [LocallyOfFiniteType p] (x : X) : (stalkScalar p x).EssFiniteType := by
  refine RingHom.EssFiniteType.comp ?_ (LocallyOfFiniteType.stalkMap p x)
  exact Algebra.EssFiniteType.of_isLocalization (R := k)
    (S := (Spec.structureSheaf k).presheaf.stalk (p x)) (p x).asIdeal.primeCompl

variable [IsAlgClosed k]

include p in
theorem closed_domain [Smooth p] (x : ClosedPoint X) : IsDomain (X.presheaf.stalk x.val) := by
  letI := (stalkScalar p x.val).toAlgebra
  haveI : Algebra.FormallySmooth k (X.presheaf.stalk x.val) := scalar_smooth p _
  haveI : Algebra.EssFiniteType k (X.presheaf.stalk x.val) := scalar_essential p _
  haveI := Algebra.EssFiniteType.isNoetherianRing k (X.presheaf.stalk x.val)
  apply domain k
  change Function.Surjective ((X.residue x.val).hom.comp (stalkScalar p x.val))
  rw [scalar_residue]
  letI := (residueMap p x.val).toAlgebra
  haveI : Module.Finite k (X.residueField x.val) := residueMap_finite p x
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := X.residueField x.val)).2

theorem generization_domain {x y : X} (h : x ⤳ y) [IsDomain (X.presheaf.stalk y)] :
    IsDomain (X.presheaf.stalk x) := by
  let g := Spec.map (X.presheaf.stalkSpecializes h)
  let f := X.fromSpecStalk y
  have hg : g ≫ f = X.fromSpecStalk x := Scheme.SpecMap_stalkSpecializes_fromSpecStalk h
  have hi : IsIso (Scheme.stalkClosedPointTo (g ≫ f)) := by
    rw [hg, Scheme.stalkClosedPointTo_fromSpecStalk]
    infer_instance
  let z := IsLocalRing.closedPoint (X.presheaf.stalk x)
  have he : f (g z) = x := by
    change (g ≫ f) z = _
    rw [hg,Scheme.fromSpecStalk_closedPoint]
  have hinj := (ConcreteCategory.bijective_of_isIso (Scheme.stalkClosedPointTo (g ≫ f))).1
  rw [Scheme.stalkClosedPointTo_comp] at hinj
  rw [← he]
  exact Function.Injective.isDomain (f.stalkMap (g z)).hom
    (fun _ _ h' => hinj (congrArg (Scheme.stalkClosedPointTo g).hom h'))

include p in
theorem stalk_domain [Smooth p] (x : X) : IsDomain (X.presheaf.stalk x) := by
  haveI := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨y,hxy,hy⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty x).closure
    isClosed_closure.isLocallyClosed
  haveI := closed_domain p ⟨y,hy⟩
  exact generization_domain (specializes_iff_mem_closure.mpr hxy)

include p in
theorem reduced [Smooth p] : AlgebraicGeometry.IsReduced X := by
  haveI : ∀ x : X, IsDomain (X.presheaf.stalk x) := stalk_domain p
  exact isReduced_of_isReduced_stalk X

end
end ConjectureE.SmoothDomain
