import ConjectureE.SheafLift.DoubleShift

/-! # A split comparison of degree-two representatives -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift.SliceTest
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000

universe u v w
variable {C D : Type u} [Category.{v} C] [Category.{v} D] [Abelian C] [Abelian D]
    [EnoughInjectives C] [EnoughInjectives D] (F : C ⥤ D) [F.Additive]
    {A : C} {B : D}

/-- Lift a coefficient map in the reverse direction, one step at a time.
Only the image of the middle object of the row has to be injective. -/
def backwardRow [Injective (F.obj (mid A))] (u : B ⟶ F.obj A) :
    row B ⟶ (row A).map F := by
  let v := Injective.factorThru (u ≫ F.map (Injective.ι A)) (Injective.ι B)
  have he : Injective.ι B ≫ v = u ≫ F.map (Injective.ι A) := Injective.comp_factorThru ..
  have hz : Injective.ι B ≫ v ≫ F.map (proj A) = 0 := by
    rw [← Category.assoc,he,Category.assoc,← F.map_comp,proj,cokernel.condition,F.map_zero,comp_zero]
  exact ⟨u,v,cokernel.desc _ _ hz,he.symm,(cokernel.π_desc ..).symm⟩

variable [HasExt.{w} D] {M : D}

theorem shift_endomorphism (l : row B ⟶ row B) {r : ℕ} (a : Ext.{w} M (nextObj B) r) :
    extPost (shift a) l.τ₁ = shift (extPost a l.τ₃) := by
  unfold extPost shift
  rw [Ext.comp_assoc_of_third_deg_zero,
    ShortComplex.ShortExact.extClass_naturality (exact_row B) (exact_row B) l,
    Ext.comp_assoc_of_second_deg_zero]

theorem class_endomorphism (l : row B ⟶ row B) (k : row (nextObj B) ⟶ row (nextObj B))
    (he : l.τ₁ = 𝟙 B) (hk : k.τ₁ = l.τ₃) (z : M ⟶ nextObj (nextObj B)) :
    classOf.{w} (z ≫ k.τ₃) = classOf.{w} z := by
  have h := shift_endomorphism l (shift (Ext.mk₀.{w} z))
  rw [he,← hk,shift_endomorphism k,extPost,extPost,Ext.comp_mk₀_id,Ext.mk₀_comp_mk₀] at h
  exact h.symm

theorem compare_onto [Injective (F.obj (mid A))] [Injective (F.obj (mid (nextObj A)))]
    (l : (row A).map F ⟶ row B) (k : (row (nextObj A)).map F ⟶ row (nextObj B))
    (he : IsIso l.τ₁) (hk : k.τ₁ = l.τ₃) (a : Ext.{w} M B 2) :
    ∃ z, classOf.{w} (z ≫ k.τ₃) = a := by
  obtain ⟨w,rfl⟩ := represented a
  let v := backwardRow F (A := A) (B := B) (inv l.τ₁)
  let t := backwardRow F (A := nextObj A) (B := nextObj B) v.τ₃
  refine ⟨w ≫ t.τ₃,?_⟩
  rw [Category.assoc]
  exact class_endomorphism (v ≫ l) (t ≫ k) (IsIso.inv_hom_id _)
    (congrArg (v.τ₃ ≫ ·) hk) _

end
end ConjectureE.SheafLift.SliceTest
