import ConjectureEGeometry.AuxiliaryFundamentalGroup
import ConjectureE.EtaleScheme.IntegralCovers

/-! # Integral pointed detection on locally finite-type smooth schemes -/

namespace ConjectureE.GeometricCohomology.Jet.Analytification.Comparison
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open EtaleScheme
open scoped unitInterval

open TopologicalSpace
variable {X U : Scheme.{0}} {k Ω : Type} [Field k] [Field Ω]

/-- The clopen component argument is local on the source, so no
quasi-compactness assumption on the smooth scheme is needed. -/
theorem clopen (p : X ⟶ Spec (.of k)) [Smooth p]
    {C : Set X} (h : C ∈ irreducibleComponents X) : IsClopen C := by
  refine ⟨isClosed_of_mem_irreducibleComponents _ h,isOpen_iff_forall_mem_open.mpr ?_⟩
  intro x hx
  obtain ⟨i,y,rfl⟩ := X.affineCover.exists_eq x
  let f := X.affineCover.f i
  haveI : ∀ z : X.affineCover.X i, IsDomain ((X.affineCover.X i).presheaf.stalk z) :=
    stalk_over_field (f ≫ p)
  haveI : IsNoetherian (X.affineCover.X i) := (AlgebraicGeometry.isNoetherian_iff _).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian (f ≫ p),inferInstance⟩
  have hp := preimage_mem_irreducibleComponents h f.isOpenEmbedding ⟨_,hx,y,rfl⟩
  exact ⟨_,Set.image_preimage_subset f C,
    f.isOpenEmbedding.isOpenMap _ (SmoothDomain.component_clopen hp).2,⟨y,hx,rfl⟩⟩

theorem component (p : X ⟶ Spec (.of k)) [Smooth p]
    (x : Spec (.of Ω) ⟶ X) :
    ∃ V : X.Opens, Set.range x ⊆ Set.range V.ι ∧ IsIntegral V.toScheme ∧
      IsClosedImmersion V.ι := by
  obtain ⟨z,hz⟩ := Set.range_nonempty x
  have H := irreducibleComponent_mem_irreducibleComponents z
  have hc := clopen p H
  let V : X.Opens := ⟨_,hc.2⟩
  refine ⟨V,?_,?_,?_⟩
  · rw [Scheme.Opens.range_ι]
    exact (isPreconnected_range x.continuous).subset_isClopen hc
      ⟨z,hz,mem_irreducibleComponent⟩
  · haveI : ∀ a : V.toScheme, IsDomain (V.toScheme.presheaf.stalk a) :=
      stalk_over_field (V.ι ≫ p)
    exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
      ⟨isIrreducible_iff_irreducibleSpace.mp H.1,isReduced_of_isReduced_stalk _⟩
  · apply IsClosedImmersion.of_isPreimmersion
    rw [Scheme.Opens.range_ι]
    exact hc.1

/-- Over a smooth scheme the detection may be taken on
an integral cover by retaining just the component of the marked lift. -/
theorem detect (p : U ⟶ Spec (.of k)) [Smooth p]
    {η : Spec (.of Ω) ⟶ U} {V : Set (Fundamental η)} (h : IsOpen V) (h1 : 1 ∈ V) :
    ∃ (C : Cover U) (x : Points C η), IsIntegral C.X ∧
      ∀ g : Fundamental η, onFibre C g x = x → g ∈ V := by
  obtain ⟨D,y,hy⟩ := pointed_detection h h1
  obtain ⟨W,hw,hi,hc⟩ := component (D.p ≫ p) y.val
  let C : Cover U := ⟨W.toScheme,W.ι ≫ D.p⟩
  let f : C ⟶ D := ⟨W.ι,rfl⟩
  let u := IsOpenImmersion.lift W.ι y.val hw
  have he : u ≫ W.ι = y.val := IsOpenImmersion.lift_fac ..
  let x : Points C η := ⟨u,by
    change u ≫ W.ι ≫ D.p = _
    rw [← Category.assoc,he,y.property]⟩
  have hx : mapPoint f x = y := Subtype.ext he
  refine ⟨C,x,hi,fun g hg => hy g ?_⟩
  rw [← hx,onFibre_naturality,hg]

end
end ConjectureE.GeometricCohomology.Jet.Analytification.Comparison
