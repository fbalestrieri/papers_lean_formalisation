import ConjectureEGeometry.BrauerCoproductCharts
import ConjectureEGeometry.BrauerComponentTransfer
import ConjectureEGeometry.BrauerBaseChangeCoefficients

/-! # The étale sheaf norm of a finite coproduct

The component restriction on the direct image of the sheaf of units is
pullback along the inclusions on each test scheme. On the cover-dense family
of simultaneous affine free charts the determinant calculation therefore
identifies the global sheaf norm with the sum of the component sheaf norms.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X Y : Scheme.{u}} (p : X ⟶ Y)

theorem componentUnits_on_section {Z : Scheme.{u}} (j : Z ⟶ X) (U : Y.Etale) (x : Γ(pullback U.hom p, ⊤)ˣ) :
    (componentUnits j p).hom.app (op U) (unitSection X ((etaleBaseChange p).obj U) x) =
      unitSection Z ((etaleBaseChange (j ≫ p)).obj U) (Units.map (componentTestMap p j U).appTop.hom.toMonoidHom x) := by
  change (multiplicativeGroup Z).obj.map (((etaleBaseChangeComp j p).hom.app U).op)
    ((unitsToDirectImage j).hom.app (op ((etaleBaseChange p).obj U)) _) = _
  rw [restriction_unitSection]
  exact map_unitSection ((etaleBaseChangeComp j p).hom.app U) (Units.map (pullback.fst (pullback.snd U.hom p) j).appTop.hom.toMonoidHom x)

private theorem sheaf_sum_apply {S : Scheme.{u}} {F G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}} {ι : Type u}
    [Fintype ι] (m : ι → (F ⟶ G)) (U : S.Etaleᵒᵖ) (x : F.obj.obj U) :
    (∑ i, m i).hom.app U x = ∑ i, (m i).hom.app U x := by
  change (((sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u}).map (∑ i, m i)).app U) x = _
  rw [Functor.map_sum, NatTrans.app_sum]
  change (AddCommGrpCat.homAddEquiv (∑ i, (m i).hom.app U)) x = _
  rw [map_sum, AddMonoidHom.finsetSum_apply]
  rfl

variable {ι : Type u} [Fintype ι] {Z : ι → Scheme.{u}} (j : ∀ i, Z i ⟶ X)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [∀ i, IsFinite (j i ≫ p)]
    [∀ i, Flat (j i ≫ p)] [∀ i, LocallyOfFinitePresentation (j i ≫ p)]

/-- The determinant norm on the entire étale sheaf of a finite coproduct
is the sum (multiplicatively, the product) of the norms of its components. -/
theorem finiteFlatNorm_coproduct (hc : IsColimit (Cofan.mk X j)) :
    finiteFlatNorm p = ∑ i, componentUnits (j i) p ≫ finiteFlatNorm (j i ≫ p) := by
  classical
  let F := ObjectProperty.ι (simultaneousFreeCharts p (fun i => j i ≫ p))
  letI : F.IsCoverDense Y.smallEtaleTopology := simultaneousFreeCharts_coverDense p _
  apply Sheaf.hom_ext
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := F) (ℱ' := multiplicativeGroup Y)).symm.injective
  apply NatTrans.ext
  funext T
  apply AddCommGrpCat.hom_ext
  ext x
  let U := F.obj T.unop
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso ((unitsSheafIso X).hom.app (op ((etaleBaseChange p).obj U)))).surjective x
  let t := Additive.toMul z
  change (finiteFlatNorm p).hom.app (op U) (unitSection X ((etaleBaseChange p).obj U) t) =
    (∑ i, componentUnits (j i) p ≫ finiteFlatNorm (j i ≫ p)).hom.app (op U) _
  rw [norm_unitSection, sheaf_sum_apply]
  have term (i : ι) : (componentUnits (j i) p ≫ finiteFlatNorm (j i ≫ p)).hom.app (op U)
      (unitSection X ((etaleBaseChange p).obj U) t) = unitSection Y U (normSection (j i ≫ p) U
        (Units.map (componentTestMap p (j i) U).appTop.hom.toMonoidHom t)) := by
    change (finiteFlatNorm (j i ≫ p)).hom.app (op U) ((componentUnits (j i) p).hom.app (op U) _) = _
    rw [componentUnits_on_section, norm_unitSection]
  apply Eq.trans _ (Finset.sum_congr rfl fun i _ => (term i).symm)
  rw [normSection_coproduct_on_chart p j hc U T.unop.property t]
  change (unitsSheafIso Y).hom.app (op U) (Additive.ofMul _) = ∑ i, (unitsSheafIso Y).hom.app (op U) (Additive.ofMul _)
  let v (i : ι) : Γ(U.left, ⊤)ˣ := normSection (j i ≫ p) U (Units.map (componentTestMap p (j i) U).appTop.hom.toMonoidHom t)
  exact (congrArg (fun y => (unitsSheafIso Y).hom.app (op U) y) (ofMul_prod Finset.univ v)).trans
    (map_sum ((unitsSheafIso Y).hom.app (op U)).hom (fun i => Additive.ofMul (v i)) Finset.univ)

end
end ConjectureEGeometry.EtaleBrauer
