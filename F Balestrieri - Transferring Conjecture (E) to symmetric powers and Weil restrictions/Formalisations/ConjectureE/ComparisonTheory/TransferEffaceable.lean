import ConjectureE.ComparisonTheory.TransferProjection

/-! # From generic effacement to all étale neighbourhoods -/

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

namespace Transfer

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement Godement.System ConjectureE.ComparisonTheory
open Lefschetz.Analytic

open ConjectureE.EtaleScheme Node Node.Cohomology

theorem EffacedAt.extend (i : Y ⟶ X) [Etale i] (hi : i ≫ p = q)
    (s : Singular (points p) (ZMod n) k) (y : Y)
    (h : EffacedAt q (restrict (analyticMap i hi) (ZMod n) k s) y) :
    EffacedAt p s (i y) := by
  obtain ⟨T,v,_,_,⟨t,ht⟩,hv⟩ := h
  have he : (v ≫ i) ≫ p = v ≫ q := by rw [Category.assoc,hi]
  refine ⟨T,v ≫ i,inferInstance,inferInstance,⟨t,congrArg i ht⟩,
    kill_over (v ≫ i) he s ?_⟩
  have H : analyticMap (v ≫ i) he = analyticMap v (p := q) rfl ≫ analyticMap i hi := by
    apply TopCat.hom_ext
    exact ContinuousMap.ext fun _ => Subtype.ext (Category.assoc ..).symm
  rw [H,restrict_comp]
  exact hv

theorem EffacedAt.closed (proj : ProjectionTest) (gen : GenericEffacement n r)
    (p : X ⟶ Spec CField) [Smooth p] (hk : 0 < k) (hr : k ≤ r)
    (s : Singular (points p) (ZMod n) k)
    (x : X) (hx : IsClosed ({x} : Set X)) : EffacedAt p s x := by
  obtain ⟨A,hA,i,_,a,rfl⟩ := SheafLift.integral_chart p x
  haveI := (affine_isIntegral_iff A).mpr hA
  obtain ⟨B,j,c,m,_,⟨b,rfl⟩,hc,hc'⟩ := Comparison.affine_chart (i ≫ p) a
  letI : Algebra ℂ B := c.toAlgebra
  haveI := hc'.toAlgebra
  haveI : Nonempty (Spec B) := ⟨b⟩
  haveI := (affine_isIntegral_iff B).mp (isIntegral_of_isOpenImmersion j)
  have he : (j ≫ i) ≫ p = sp (algebraMap ℂ B) := (Category.assoc ..).trans hc
  have hb : IsClosed ({b} : Set (Spec B)) :=
    preimage_closedPoints_subset (j ≫ i).isOpenEmbedding.injective (j ≫ i).continuous
      (show b ∈ (j ≫ i) ⁻¹' closedPoints X from hx)
  exact EffacedAt.extend (j ≫ i) he s b (EffacedAt.chart proj gen (m := m) b hb hk hr _)

theorem EffacedAt.everywhere (proj : ProjectionTest) (gen : GenericEffacement n r)
    (p : X ⟶ Spec CField) [Smooth p] (hk : 0 < k) (hr : k ≤ r)
    (s : Singular (points p) (ZMod n) k) (x : X) : EffacedAt p s x := by
  haveI := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨y,hy,hy'⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
  obtain ⟨T,v,_,_,hv,h⟩ := EffacedAt.closed proj gen p hk hr s y hy'
  refine ⟨T,v,inferInstance,inferInstance,?_,h⟩
  obtain ⟨z,hz,rfl⟩ := mem_closure_iff_nhds.mp hy _
    (v.isOpenMap.isOpen_range.mem_nhds hv)
  exact hz

theorem effaceable (proj : ProjectionTest) (gen : GenericEffacement n r)
    (p : X ⟶ Spec CField) [Smooth p] : Effaceable p n r := by
  intro U _ k hk hr s x
  haveI := U.prop
  obtain ⟨T,v,_,hT,hv,h⟩ := EffacedAt.everywhere proj gen (U.hom ≫ p) hk hr s x
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (v ≫ U.hom) (by infer_instance)
  let i : V ⟶ U := MorphismProperty.Over.homMk v rfl
  refine ⟨V,i,hT,hv,?_⟩
  have he : v ≫ U.hom ≫ p = V.hom ≫ p := (Category.assoc ..).symm
  have H {q : T ⟶ Spec CField} (e : v ≫ U.hom ≫ p = q) :
      restrict (analyticMap v e) (ZMod n) k s = 0 := by subst q; exact h
  exact H he

end Transfer

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
