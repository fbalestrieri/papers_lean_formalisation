import ConjectureEGeometry.BrauerProductNorm
import ConjectureEGeometry.BrauerSimultaneousCharts

/-! # Norm on a disjoint union of finite locally free tests

Finite coproducts of schemes are universal. Their base changes to an
étale test remain coproducts, so the ring of global functions on the
pullback is the product of the rings of functions on the summands.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X Y : Scheme.{u}} (p : X ⟶ Y) {ι : Type u} [Fintype ι] {Z : ι → Scheme.{u}}
    (j : ∀ i, Z i ⟶ X)

def componentTestMap {Z : Scheme.{u}} (j : Z ⟶ X) (U : Y.Etale) :
    pullback U.hom (j ≫ p) ⟶ pullback U.hom p :=
  ((etaleBaseChangeComp j p).hom.app U).left ≫ pullback.fst (pullback.snd U.hom p) j

@[reassoc] theorem componentTestMap_fst {Z : Scheme.{u}} (j : Z ⟶ X) (U : Y.Etale) :
    componentTestMap p j U ≫ pullback.fst U.hom p = pullback.fst U.hom (j ≫ p) := by
  rw [componentTestMap, Category.assoc]
  exact MorphismProperty.Over.pullbackComp_left_fst_fst (P := @Etale) (Q := ⊤) j p U

@[reassoc] theorem componentTestMap_snd {Z : Scheme.{u}} (j : Z ⟶ X) (U : Y.Etale) :
    componentTestMap p j U ≫ pullback.snd U.hom p = pullback.snd U.hom (j ≫ p) ≫ j := by
  rw [componentTestMap, Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ j) (MorphismProperty.Over.w ((etaleBaseChangeComp j p).hom.app U))

def componentTestColimit (hc : IsColimit (Cofan.mk X j)) (U : Y.Etale) :
    IsColimit (Cofan.mk (pullback U.hom p) (fun i => componentTestMap p (j i) U)) := by
  let universal := (FinitaryExtensive.isVanKampen_finiteCoproducts hc).isUniversal
  exact (universal.nonempty_isColimit_of_isPullback_left (fun i => j i ≫ p) p U.hom
    (fun i => pullback.fst U.hom (j i ≫ p)) (fun i => pullback.snd U.hom (j i ≫ p))
    (fun i => IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
    (Cofan.mk (pullback U.hom p) (fun i => componentTestMap p (j i) U)) (Iso.refl _) (by intro i; rfl)
    (by intro i; simpa only [Iso.refl_hom, Category.id_comp] using componentTestMap_fst p (j i) U)
    (by intro i; simpa only [Iso.refl_hom, Category.id_comp] using componentTestMap_snd p (j i) U)).some

private noncomputable def sectionsIso {V : Scheme.{u}} {W : ι → Scheme.{u}} (a : ∀ i, W i ⟶ V)
    (hc : IsColimit (Cofan.mk V a)) :
    Γ(V, ⊤) ≅ CommRingCat.of ((i : ι) → Γ(W i, ⊤)) := by
  let c := (Cofan.mk V a).op
  let hs := (Fan.isLimitMapConeEquiv Scheme.Γ _ c) (isLimitOfPreserves Scheme.Γ (Cofan.IsColimit.op hc))
  exact hs.conePointUniqueUpToIso (CommRingCat.piFanIsLimit _)

omit [Fintype ι] in
private theorem sectionsIso_apply {V : Scheme.{u}} {W : ι → Scheme.{u}} (a : ∀ i, W i ⟶ V)
    (hc : IsColimit (Cofan.mk V a)) (x : Γ(V, ⊤)) (i : ι) : (sectionsIso a hc).hom x i = (a i).appTop x := by
  let c := (Cofan.mk V a).op
  let hs := (Fan.isLimitMapConeEquiv Scheme.Γ _ c) (isLimitOfPreserves Scheme.Γ (Cofan.IsColimit.op hc))
  exact ConcreteCategory.congr_hom (hs.conePointUniqueUpToIso_hom_comp (CommRingCat.piFanIsLimit _) ⟨i⟩) x

variable [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [∀ i, IsFinite (j i ≫ p)]
    [∀ i, Flat (j i ≫ p)] [∀ i, LocallyOfFinitePresentation (j i ≫ p)]

/-- On simultaneous free charts the restriction to factors takes the norm
of a unit to the product of its component norms. -/
theorem normSection_coproduct_on_chart (hc : IsColimit (Cofan.mk X j)) (U : Y.Etale)
    (good : simultaneousFreeCharts p (fun i => j i ≫ p) U) (x : Γ(pullback U.hom p, ⊤)ˣ) :
    normSection p U x = ∏ i, normSection (j i ≫ p) U (Units.map (componentTestMap p (j i) U).appTop.hom.toMonoidHom x) := by
  classical
  rw [normSection_on_chart p U good.1]
  simp_rw [fun i => normSection_on_chart (j i ≫ p) U (good.2 i)]
  let R := Γ(U.left, ⊤)
  let A := Γ(pullback U.hom p, ⊤)
  let B (i : ι) := Γ(pullback U.hom (j i ≫ p), ⊤)
  letI : Algebra R A := (pullback.fst U.hom p).appTop.hom.toAlgebra
  letI (i : ι) : Algebra R (B i) := (pullback.fst U.hom (j i ≫ p)).appTop.hom.toAlgebra
  letI (i : ι) : Module.Free R (B i) := (good.2 i).2.2
  letI (i : ι) : Module.Finite R (B i) := (good.2 i).2.1
  let a := fun i => componentTestMap p (j i) U
  let hs := componentTestColimit p j hc U
  let e : A ≃ₐ[R] ((i : ι) → B i) := AlgEquiv.ofRingEquiv (f := (sectionsIso a hs).commRingCatIsoToRingEquiv) (by
    intro r
    funext i
    change (sectionsIso a hs).hom ((pullback.fst U.hom p).appTop r) i = (pullback.fst U.hom (j i ≫ p)).appTop r
    rw [sectionsIso_apply]
    change (a i ≫ pullback.fst U.hom p).appTop r = _
    rw [componentTestMap_fst])
  apply Units.ext
  rw [Units.coe_prod]
  change Algebra.norm R x.val = ∏ i, Algebra.norm R ((a i).appTop x.val)
  rw [← Algebra.norm_eq_of_algEquiv e x.val, AffineNorm.norm_pi]
  exact Finset.prod_congr rfl fun i _ => congrArg (Algebra.norm R) (sectionsIso_apply a hs x.val i)
end
end ConjectureEGeometry.EtaleBrauer
