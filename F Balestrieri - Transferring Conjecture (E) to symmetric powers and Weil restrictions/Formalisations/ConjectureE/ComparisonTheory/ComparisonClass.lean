import ConjectureE.ComparisonTheory.ComparisonTopology
import ConjectureE.ComparisonTheory.ComparisonQuotient
import ConjectureE.ComparisonTheory.GodementComparison
import ConjectureE.ComparisonTheory.Effaceable

/-! # The analytic class of a section of the étale cycle sheaf -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace Comparison

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement

variable {K L M : Type} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]

variable (p : X ⟶ Spec CField)

open Lefschetz.Analytic Node Node.Cohomology ConjectureE.ComparisonTheory

variable [Smooth p]

section
variable [IsSeparated p] [QuasiCompact p] (K : Type) [CommRing K] (k : ℕ)

def compare : (coeff p K).H k ≃+ Singular (points p) K k := by
  letI : T2Space (points p) := hausdorff p
  letI : ParacompactSpace (points p) := paracompact p
  exact Co.singularEquiv (X := points p) (contractible_local p) k K

variable {p} [Smooth q] [IsSeparated q] [QuasiCompact q]

theorem compare_natural (i : Y ⟶ X) (hi : i ≫ p = q) {L : Type} [CommRing L] (φ : K →+* L)
    (s : (coeff p K).H k) :
    compare q L k ((System.constantMap (overMap_continuous i hi) φ.toAddMonoidHom).map
      (overMap_continuous i hi) k s) =
      induced (push (analyticMap i hi)) φ k (compare p K k s) := by
  letI : T2Space (points p) := hausdorff p
  letI : ParacompactSpace (points p) := paracompact p
  letI : T2Space (points q) := hausdorff q
  letI : ParacompactSpace (points q) := paracompact q
  exact Co.natural (contractible_local p) (contractible_local q) (analyticMap i hi) φ k s

end

omit [Smooth p] in
theorem affine_sep [IsAffine X] : IsSeparated p := IsSeparated.of_isAffineHom p

omit [Smooth p] in
theorem affine_qc [IsAffine X] : QuasiCompact p :=
  (quasiCompact_iff_compactSpace p).mpr inferInstance

theorem lift_affine (h : Effaceable p n r) (hk : k+1 ≤ r)
    (U : X.Etale) [IsAffine U.left] (s : Sec (cycles p (ZMod n) (k+1)) U) (x : U.left) :
    ∃ (V : X.Etale) (i : V ⟶ U), x ∈ Set.range i.left ∧
      ∃ t, atTest (spill p (ZMod n) k) V t = res _ i s := by
  haveI := U.prop
  haveI := affine_sep (X := U.left) (U.hom ≫ p)
  haveI := affine_qc (X := U.left) (U.hom ≫ p)
  let c := (coeff (U.hom ≫ p) (ZMod n)).cls (k+1) (identify p (ZMod n) (k+1) U s)
  let d := compare (U.hom ≫ p) (ZMod n) (k+1) c
  obtain ⟨V,i,hf,hx,he⟩ := h U (k+1) (Nat.succ_pos k) hk d x
  haveI := V.prop
  haveI := affine_sep (X := V.left) (V.hom ≫ p)
  haveI := affine_qc (X := V.left) (V.hom ≫ p)
  have hz : (coeff (V.hom ≫ p) (ZMod n)).cls (k+1)
      (identify p (ZMod n) (k+1) V (res _ i s)) = 0 := by
    apply (compare (V.hom ≫ p) (ZMod n) (k+1)).injective
    rw [map_zero,identify_res]
    exact (compare_natural (ZMod n) (k+1) i.left (test_over p i) (RingHom.id _) c).trans he
  obtain ⟨t,ht⟩ := (System.cls_zero_succ ..).mp hz
  refine ⟨V,i,hx,t,(identify p (ZMod n) (k+1) V).injective ?_⟩
  rw [identify_spill]
  exact ht

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
