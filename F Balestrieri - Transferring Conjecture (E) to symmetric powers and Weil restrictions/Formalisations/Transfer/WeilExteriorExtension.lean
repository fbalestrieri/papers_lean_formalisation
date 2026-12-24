import Transfer.ExteriorRational

/-! # Exterior products commute with arbitrary scalar extension

For §6 the extension is a completion of a number field. To handle
transcendental extensions, a tuple with closed coordinates is first
lifted to a common algebraic closure inside the testing field.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ProjectiveWeil (OverHom overComp basePoints)
namespace ConjectureE.Transfer.Weil.SchemeProduct
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000

variable {I k : Type} [Field k] {X : I → Scheme.{0}} {Y : Scheme.{0}}
    {p : ∀ i, X i ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    (D : SchemeProduct p q) (L : Type) [Field L] [Algebra k L]

/-- The projections after scalar extension still have the product property. -/
def scalar : SchemeProduct (fun i => structureMap L (p i)) (structureMap L q) where
  proj i := ⟨extendMap L q (p i) (D.proj i).val (D.proj i).property,extendMap_snd ..⟩
  universal {T} t := by
    let e := (basePoints q (toBase k L) t).trans
      ((D.coordinates _).trans (Equiv.piCongrRight fun i =>
        (basePoints (p i) (toBase k L) t).symm))
    convert e.bijective using 1
    funext x
    funext i
    symm
    apply (basePoints (p i) (toBase k L) t).injective
    simp only [e,Equiv.trans_apply,Equiv.piCongrRight_apply,Pi.map_apply,Equiv.apply_symm_apply]
    apply Subtype.ext
    change (x.val ≫ projection L q) ≫ (D.proj i).val =
      (x.val ≫ extendMap L q (p i) (D.proj i).val (D.proj i).property) ≫ projection L (p i)
    rw [Category.assoc,Category.assoc,extendMap_fst]

theorem scalar_proj (i : I) :
    ((D.scalar L).proj i).val ≫ projection L (p i) = projection L q ≫ (D.proj i).val :=
  extendMap_fst _ _ _ _ (D.proj i).property

variable [CharZero k] [∀ i, IsProper (p i)] [IsProper q] [Fintype I]

/-- The product formula for the multiplicity holds even at points over
algebraically closed extensions of infinite transcendence degree. -/
theorem value_exterior_any (z : ∀ i, ZeroCycle (X i)) {Ω : Type} [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] (x : Points q Ω) :
    value (D.exterior z) x.val = ∏ i, value (z i) (x.val ≫ (D.proj i).val) := by
  let e : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure k) Ω := e.toRingHom.toAlgebra
  haveI : IsScalarTower k (AlgebraicClosure k) Ω :=
    IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  by_cases h : ∃ y : Points q (AlgebraicClosure k), extend (AlgebraicClosure k) q y = x
  · obtain ⟨y,rfl⟩ := h
    change value (D.exterior z) (toBase _ _ ≫ y.val) =
      ∏ i, value (z i) ((toBase _ _ ≫ y.val) ≫ (D.proj i).val)
    rw [value_comp,D.value_exterior]
    exact Finset.prod_congr rfl fun i _ => by rw [Category.assoc,value_comp]
  have hx : ¬ IsClosed {x.val (IsLocalRing.closedPoint Ω)} :=
    fun hu => h (lift_closed (AlgebraicClosure k) q x hu)
  have hn : ¬ ∀ i, IsClosed {(x.val ≫ (D.proj i).val) (IsLocalRing.closedPoint Ω)} := by
    intro hi
    choose y hy using fun i =>
      lift_closed (AlgebraicClosure k) (p i) (overComp x (D.proj i)) (hi i)
    refine h ⟨D.lift _ y,D.hom_ext _ ?_⟩
    intro i
    change (toBase _ _ ≫ (D.lift _ y).val) ≫ (D.proj i).val = _
    rw [Category.assoc,D.lift_proj]
    exact congrArg Subtype.val (hy i)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  rw [value,multiplicity,dif_neg hx]
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [value,multiplicity,dif_neg hi])).symm

variable [CharZero L]

theorem baseChange_exterior (z : ∀ i, ZeroCycle (X i)) :
    baseChange L q (D.exterior z) =
      (D.scalar L).exterior (fun i => baseChange L (p i) (z i)) := by
  let Ω := AlgebraicClosure L
  apply ext_value (structureMap L q) Ω
  intro x
  let y : Points q Ω := ⟨x.val ≫ projection L q,by
    change (_ ≫ pullback.fst _ _) ≫ _ = _
    rw [Category.assoc,pullback.condition,← Category.assoc]
    change (x.val ≫ structureMap L q) ≫ toBase k L = _
    rw [x.property,toBase,toBase,toBase,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k L Ω).symm)⟩
  rw [(D.scalar L).value_exterior,value_baseChange q _ x]
  refine (D.value_exterior_any z y).trans (Finset.prod_congr rfl fun i _ => ?_)
  refine Eq.trans ?_ (value_baseChange (p i) (z i) (overComp x ((D.scalar L).proj i))).symm
  change value (z i) ((x.val ≫ projection L q) ≫ (D.proj i).val) =
    value (z i) ((x.val ≫ ((D.scalar L).proj i).val) ≫ projection L (p i))
  rw [Category.assoc,Category.assoc,D.scalar_proj]

theorem scalarExtension_product (a : ∀ i, CH0 (p i)) :
    CH0.scalarExtension L q (D.product a) =
      (D.scalar L).product (fun i => CH0.scalarExtension L (p i) (a i)) := by
  choose z hz using fun i => CH0.mk_surjective (p i) (a i)
  rw [← funext hz,D.product_mk,CH0.scalarExtension_mk,D.baseChange_exterior]
  simp only [CH0.scalarExtension_mk,product_mk]

end
end ConjectureE.Transfer.Weil.SchemeProduct
