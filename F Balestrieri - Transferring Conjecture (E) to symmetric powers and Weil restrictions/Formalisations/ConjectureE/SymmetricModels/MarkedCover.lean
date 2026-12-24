import ConjectureE.SymmetricModels.Ordered
import ConjectureE.GeometricCohomology.CompareComponents

/-! # A dominant finite map distinguished by étale markings is étale -/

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

open CurveMap
open GeometricCohomology.Jet.Analytification.Comparison

theorem finite_into_cover [IsIntegral V] [IsIntegral U] (p : V ⟶ space k) [Smooth p]
    (q : U ⟶ V) [IsFinite q] [IsDominant q] (f : P ⟶ V) [Etale f] [IsFinite f]
    (l : U ⟶ P) [Mono l] (hl : l ≫ f = q) : Etale q := by
  let x := genericMorphism U ≫ l
  obtain ⟨W,hW,hw,_⟩ := component (f ≫ p) x
  have hr : Set.range l ⊆ Set.range W.ι := by
    refine (isPreconnected_range l.continuous).subset_isClopen
      ⟨W.ι.isClosedMap.isClosed_range,W.ι.isOpenMap.isOpen_range⟩ ?_
    let c := IsLocalRing.closedPoint U.functionField
    exact ⟨x c,⟨genericMorphism U c,rfl⟩,hW ⟨_,rfl⟩⟩
  let g := IsOpenImmersion.lift _ _ hr
  have hg : g ≫ W.ι = l := IsOpenImmersion.lift_fac ..
  have he : g ≫ W.ι ≫ f = q := by rw [← Category.assoc,hg,hl]
  haveI : IsDominant (W.ι ≫ f) := open_dominant_map _
  haveI : IsDominant (g ≫ W.ι ≫ f) := he.symm ▸ ‹IsDominant q›
  haveI : IsFinite (g ≫ W.ι ≫ f) := he.symm ▸ ‹IsFinite q›
  haveI : IsDominant g := dominant_left _ (W.ι ≫ f)
  haveI : IsFinite g := IsFinite.of_comp _ (W.ι ≫ f)
  haveI : Mono (g ≫ W.ι) := hg.symm ▸ ‹Mono l›
  haveI : Mono g := mono_of_mono g W.ι
  haveI : IsClosedImmersion g := (IsClosedImmersion.iff_isFinite_and_mono g).mpr
    ⟨inferInstance,inferInstance⟩
  haveI : Surjective g :=
    ⟨fun y => (g.isClosedMap.isClosed_range.closure_eq.le (g.denseRange y))⟩
  haveI := isIso_of_isClosedImmersion_of_surjective g
  rw [← he]
  infer_instance

open AuxiliaryProduct
variable {m : ℕ}

theorem finite_markings [IsIntegral V] [IsIntegral U] (p : V ⟶ space k) [Smooth p]
    (q : U ⟶ V) [IsFinite q] [IsDominant q] (B : Fin m → Over V)
    (hf : ∀ i, IsFinite (B i).hom) (he : ∀ i, Etale (B i).hom)
    (a : ∀ i, U ⟶ (B i).left) (ha : ∀ i, a i ≫ (B i).hom = q)
    (sep : ∀ {S : Scheme.{0}} (x y : S ⟶ U), x ≫ q = y ≫ q →
      (∀ i, x ≫ a i = y ≫ a i) → x = y) : Etale q := by
  let f (i) : Over.mk q ⟶ B i := Over.homMk (a i) (ha i)
  let l := AuxiliaryProduct.lift B f
  haveI : Etale (product B).hom := property_product _ B he
  haveI : IsFinite (product B).hom := property_product _ B hf
  have hl : l.left ≫ (product B).hom = q := Over.w l
  haveI : Mono l.left := by
    constructor
    intro W x y h
    apply sep
    · rw [← hl,← Category.assoc,← Category.assoc y,h]
    intro i
    have H : l.left ≫ (AuxiliaryProduct.projection B i).left = a i :=
      congrArg (fun m => m.left) (lift_projection B f i)
    rw [← H,← Category.assoc,← Category.assoc y,h]
  exact finite_into_cover p q (product B).hom l.left hl

end
end ConjectureE.Symmetric
