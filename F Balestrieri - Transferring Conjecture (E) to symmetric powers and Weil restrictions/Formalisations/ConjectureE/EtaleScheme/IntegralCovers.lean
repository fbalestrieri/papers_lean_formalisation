import ConjectureE.EtaleScheme.SchemeFundamental

/-! # Integral pointed covers over a smooth base -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureE.EtaleScheme
open Infinitesimal TopologicalSpace Topology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X U : Scheme.{0}} {k Ω : Type} [Field k] [Field Ω]

/-- Domain stalks descend from the algebraic closure, since the local
maps of the projection are faithfully flat. -/
theorem stalk_over_field (p : X ⟶ Spec (.of k)) [Smooth p] (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  let L := AlgebraicClosure k
  let t := spec (algebraMap k L)
  haveI : Surjective t := ⟨fun _ => ⟨IsLocalRing.closedPoint L,Subsingleton.elim ..⟩⟩
  haveI : Flat t := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let f := pullback.fst p t
  obtain ⟨y,rfl⟩ := f.surjective x
  haveI := SmoothDomain.stalk_domain (pullback.snd p t) y
  letI := (f.stalkMap y).hom.toAlgebra
  have hf : (f.stalkMap y).hom.FaithfullyFlat :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f y) (f.toLRSHom.prop y)
  exact Function.Injective.isDomain (f.stalkMap y).hom hf.injective

theorem integral_neighbourhood (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    (x : Spec (.of Ω) ⟶ X) :
    ∃ V : X.Opens, Set.range x ⊆ Set.range V.ι ∧ IsIntegral V.toScheme ∧
      IsClosedImmersion V.ι := by
  obtain ⟨z,hz⟩ := Set.range_nonempty x
  haveI : ∀ a : X, IsDomain (X.presheaf.stalk a) := stalk_over_field p
  haveI : IsNoetherian X := (AlgebraicGeometry.isNoetherian_iff _).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian p,QuasiCompact.compactSpace_of_compactSpace p⟩
  have H := irreducibleComponent_mem_irreducibleComponents z
  have hc := SmoothDomain.component_clopen H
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

/-- Over a smooth quasi-compact scheme the detection may be taken on
an integral cover by retaining just the component of the marked lift. -/
theorem integral_detection (p : U ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    {η : Spec (.of Ω) ⟶ U} {V : Set (Fundamental η)} (h : IsOpen V) (h1 : 1 ∈ V) :
    ∃ (C : Cover U) (x : Points C η), IsIntegral C.X ∧
      ∀ g : Fundamental η, onFibre C g x = x → g ∈ V := by
  obtain ⟨D,y,hy⟩ := pointed_detection h h1
  obtain ⟨W,hw,hi,hc⟩ := integral_neighbourhood (D.p ≫ p) y.val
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
end ConjectureE.EtaleScheme
