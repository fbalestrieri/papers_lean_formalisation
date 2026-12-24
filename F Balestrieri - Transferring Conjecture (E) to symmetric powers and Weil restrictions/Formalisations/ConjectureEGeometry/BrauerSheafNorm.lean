import ConjectureEGeometry.BrauerFunctor

/-! # Transfer from the norm on étale sheaves of units

Apply direct image to an extension, pull back its first endpoint along the
diagonal of the constant integer sheaf, and push out its last endpoint along
the norm. This produces the transfer on all cohomology groups and on the
torsion in degree two. The action on a pulled-back class follows from the
unit of the étale adjunction and the degree formula on the coefficient sheaf.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 3500
universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
private abbrev Zs (S : Scheme.{u}) := (constantSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))
private abbrev unitZ := ((etaleAdj f).homEquiv _ _) ((inverseImageConstant f).hom.app (AddCommGrpCat.of (ULift.{u} ℤ)))
local instance : (etaleDirectImage f).IsRightAdjoint := (etaleAdj f).isRightAdjoint
local instance : (etaleInverseImage f).IsLeftAdjoint := (etaleAdj f).isLeftAdjoint
local instance : (etaleDirectImage f).Additive := Functor.additive_of_preserves_binary_products _
local instance : (etaleInverseImage f).Additive := Functor.additive_of_preserves_binary_products _
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
variable [PreservesFiniteColimits (etaleDirectImage f)]
variable (norm : (etaleDirectImage f).obj (multiplicativeGroup X) ⟶ multiplicativeGroup Y)

def cohomologicalTransfer (n : ℕ) :
    Sheaf.H.{u} (multiplicativeGroup X) n →+ Sheaf.H.{u} (multiplicativeGroup Y) n :=
  ((Ext.mk₀ norm).postcomp _ (Nat.add_zero n)).comp
    (((Ext.mk₀ (unitZ f)).precomp _ (Nat.zero_add n)).comp
      ((etaleDirectImage f).mapExtAddHom _ _ n))

private def restrictTorsion {M N : Type*} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) :
    AddCommGroup.torsion M →+ AddCommGroup.torsion N :=
  (g.comp (AddCommGroup.torsion M).subtype).codRestrict _ fun x => by
    change IsOfFinAddOrder (g x.val)
    have hx : IsOfFinAddOrder x.val := x.property
    obtain ⟨m, hm, hx'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, by rw [← map_nsmul, hx', map_zero]⟩

/-- The corestriction on actual cohomological Brauer groups associated to the norm. -/
def brauerTransfer : Brauer X →+ Brauer Y := restrictTorsion (cohomologicalTransfer f norm 2)

omit [PreservesFiniteColimits (etaleDirectImage f)] in
private theorem unitZ_cancel :
    unitZ f ≫ (etaleDirectImage f).map ((inverseImageConstant f).inv.app (AddCommGrpCat.of (ULift.{u} ℤ))) =
      (etaleAdj f).unit.app (Zs Y) := by
  erw [unitZ, Adjunction.homEquiv_unit, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]

omit [PreservesFiniteColimits (etaleDirectImage f)] in
private theorem unit_units : (etaleAdj f).unit.app (multiplicativeGroup Y) ≫ (etaleDirectImage f).map (inverseImageUnits f) =
    unitsToDirectImage f := by
  change ((etaleAdj f).homEquiv _ _) (inverseImageUnits f) = _
  exact Equiv.apply_symm_apply _ _

private theorem extPost_nsmul_id {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    {A B : C} {n : ℕ} (a : Ext.{u} A B n) (m : ℕ) : extPost a (m • 𝟙 B) = m • a := by
  induction m with
  | zero => simp [extPost]
  | succ m ih => rw [succ_nsmul, succ_nsmul, extPost, Ext.mk₀_add, Ext.comp_add, Ext.comp_mk₀_id]; exact congrArg (· + a) ih

/-- Transfer followed after restriction multiplies any cohomology class by the
degree as soon as the norm of pulled-back units is their degree-th power. -/
theorem cohomologicalTransfer_pullback (m : ℕ) (degree : unitsToDirectImage f ≫ norm = m • 𝟙 _)
    (n : ℕ) (b : Sheaf.H.{u} (multiplicativeGroup Y) n) :
    cohomologicalTransfer f norm n (cohomologicalPullback f n b) = m • b := by
  let F := etaleInverseImage f
  let G := etaleDirectImage f
  have eq := transport_ext_comp F G (𝟭 _) (etaleAdj f).unit (A := Zs Y) (B := multiplicativeGroup Y)
    (U := Zs X) (V := multiplicativeGroup X) (M := Zs Y) (N := multiplicativeGroup Y) b
    ((inverseImageConstant f).inv.app _) (inverseImageUnits f) (unitZ f) norm (𝟙 _) (m • 𝟙 _) (by
      erw [Category.id_comp]; exact (unitZ_cancel f).symm) (by
      erw [← degree, ← unit_units f, Category.assoc])
  apply eq.symm.trans
  erw [mapExt_id, extPre, Ext.mk₀_id_comp, extPost_nsmul_id]
  rfl

theorem brauerTransfer_pullback (m : ℕ) (degree : unitsToDirectImage f ≫ norm = m • 𝟙 _) (b : Brauer Y) :
    brauerTransfer f norm (brauerPullback f b) = m • b :=
  Subtype.ext (cohomologicalTransfer_pullback f norm m degree 2 b.val)

end
end ConjectureEGeometry.EtaleBrauer
