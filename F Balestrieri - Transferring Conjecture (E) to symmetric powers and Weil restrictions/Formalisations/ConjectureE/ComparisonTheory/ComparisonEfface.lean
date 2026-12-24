import ConjectureE.ComparisonTheory.ComparisonClass

/-! # Local effaceability makes the cycle quotients isomorphic -/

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

open ConjectureE.ComparisonTheory

variable [Smooth p]

theorem epi_of_local {A B : Ab X} (f : A ⟶ B) (h : ∀ (U : X.Etale) (s : Sec B U)
    (x : U.left), ∃ (V : X.Etale) (i : V ⟶ U), x ∈ Set.range i.left ∧
      ∃ t, atTest f V t = res _ i s) : Epi f := by
  apply (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{0} f).mp
  constructor
  intro U s
  apply (etaleSieve_cover_iff _ _).mpr
  intro x
  obtain ⟨V,i,⟨y,hy⟩,t,ht⟩ := h U s x
  exact ⟨V,i,y,⟨t,ht⟩,etale_arrow _,hy⟩

theorem spill_epi (h : Effaceable p n r) (hk : k+1 ≤ r) :
    Epi (spill p (ZMod n) k) := by
  apply epi_of_local
  intro U s x
  obtain ⟨A,i,hi,a,rfl⟩ := U.left.exists_Spec_apply_eq x
  haveI := U.prop
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (i ≫ U.hom) (by infer_instance)
  let j : V ⟶ U := MorphismProperty.Over.homMk i rfl
  haveI : IsAffine V.left := inferInstanceAs (IsAffine (Spec A))
  obtain ⟨W,l,⟨z,hz⟩,t,ht⟩ := lift_affine p h hk V (res _ j s) a
  exact ⟨W,l ≫ j,⟨z,congrArg i hz⟩,t,ht.trans (res_comp _ l j s)⟩

theorem includeQ_iso (h : Effaceable p n r) (hk : k+1 ≤ r) :
    IsIso (includeQ p (ZMod n) k) := by
  haveI : Epi (descend p (ZMod n) k ≫ includeQ p (ZMod n) k) := by
    rw [descend_include]
    exact spill_epi p h hk
  haveI := epi_of_epi (descend p (ZMod n) k) (includeQ p (ZMod n) k)
  exact isIso_of_mono_of_epi _

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
