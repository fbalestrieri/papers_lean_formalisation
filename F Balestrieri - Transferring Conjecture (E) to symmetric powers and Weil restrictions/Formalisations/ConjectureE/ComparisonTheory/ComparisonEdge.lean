import ConjectureE.ComparisonTheory.ComparisonShift

/-! # The comparison edge morphism and its unconditional injectivity -/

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

variable [Smooth p] (K : Type) [AddCommGroup K] (k : ℕ)

def quotientClass :
    Sheaf.H.{0} (quotient p K k) 0 →+ (coeff p K).H (k+1) :=
  ((coeff p K).cls (k+1)).comp (((regular p K (k+1)).toAddMonoidHom.comp
    (AddMonoidHom.mk' (fun s : integers X ⟶ quotient p K k => s ≫ includeQ p K k)
      (fun a b => Preadditive.add_comp _ _ _ a b _))).comp Ext.addEquiv₀.toAddMonoidHom)

theorem quotientClass_mk (s : integers X ⟶ quotient p K k) :
    quotientClass p K k (Ext.mk₀ s) =
      (coeff p K).cls (k+1) (regular p K (k+1) (s ≫ includeQ p K k)) := by
  change (coeff p K).cls (k+1) (regular p K (k+1)
    (Ext.addEquiv₀ (Ext.mk₀ s) ≫ includeQ p K k)) = _
  rw [show Ext.addEquiv₀ (Ext.mk₀.{0} s) = s from Ext.addEquiv₀.apply_symm_apply _]

theorem quotientClass_kernel (s : Sheaf.H.{0} (quotient p K k) 0) :
    quotientClass p K k s = 0 ↔ delta p K k 0 s = 0 := by
  obtain ⟨f,rfl⟩ := Ext.addEquiv₀.symm.surjective s
  change quotientClass p K k (Ext.mk₀ f) = 0 ↔ delta p K k 0 (Ext.mk₀ f) = 0
  rw [quotientClass_mk, System.cls_zero_succ,delta_kernel]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨g,rfl⟩ := (raw p K k).surjective t
    rw [← regular_spill] at ht
    have he : g ≫ descend p K k = f := by
      apply (cancel_mono (includeQ p K k)).mp
      rw [Category.assoc,descend_include]
      exact (regular p K (k+1)).injective ht
    exact ⟨Ext.mk₀ g,by rw [extPost,Ext.mk₀_comp_mk₀,he]⟩
  · rintro ⟨t,ht⟩
    obtain ⟨g,rfl⟩ := Ext.addEquiv₀.symm.surjective t
    change (Ext.mk₀.{0} g).comp (Ext.mk₀ (descend p K k)) (add_zero 0) = Ext.mk₀ f at ht
    rw [Ext.mk₀_comp_mk₀] at ht
    have he : g ≫ descend p K k = f := Ext.addEquiv₀.symm.injective ht
    exact ⟨raw p K k g,by rw [← regular_spill,← he,Category.assoc,descend_include]⟩

def edge : Sheaf.H.{0} (cycles p K k) 1 →+ (coeff p K).H (k+1) :=
  (delta p K k 0).liftOfRightInverse _ (Function.surjInv_eq (delta_surj p K k 0))
    ⟨quotientClass p K k,fun s => (quotientClass_kernel p K k s).mpr⟩

theorem edge_delta (s : Sheaf.H.{0} (quotient p K k) 0) :
    edge p K k (delta p K k 0 s) = quotientClass p K k s :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

theorem edge_injective : Function.Injective (edge p K k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  obtain ⟨s,rfl⟩ := delta_surj p K k 0 t
  rw [edge_delta] at ht
  exact (quotientClass_kernel p K k s).mp ht

theorem edge_surjective [IsIso (includeQ p K k)] : Function.Surjective (edge p K k) := by
  intro t
  obtain ⟨s,rfl⟩ := (coeff p K).cls_surj (k+1) t
  obtain ⟨f,rfl⟩ := (regular p K (k+1)).surjective s
  refine ⟨delta p K k 0 (Ext.mk₀ (f ≫ inv (includeQ p K k))),?_⟩
  rw [edge_delta,quotientClass_mk,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
