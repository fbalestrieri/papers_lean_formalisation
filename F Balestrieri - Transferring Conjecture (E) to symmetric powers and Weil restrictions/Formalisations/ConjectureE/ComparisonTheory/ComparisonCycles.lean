import ConjectureE.ComparisonTheory.ComparisonStageSheaf

/-! # Cycles of the analytic Godement complex on the étale site -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 135000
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

def differential : stage p K k ⟶ stage p K (k+1) where
  hom :=
    { app := fun V => AddCommGrpCat.ofHom
        (((layer (V.unop.hom ≫ p) K (k+1)).sections.subtype).comp
          ((layer (V.unop.hom ≫ p) K k).border))
      naturality := fun _ _ _ => rfl }

theorem differential_zero : differential p K k ≫ differential p K (k+1) = 0 := by
  apply sec_map_zero
  intro U s
  exact congrArg Subtype.val ((System.border_zero _).mpr
    (((layer (U.hom ≫ p) K k).border s).property))

abbrev cycles := kernel (differential p K k)
abbrev embed := kernel.ι (differential p K k)
abbrev spill := kernel.lift (differential p K (k+1)) (differential p K k)
  (differential_zero p K k)

theorem spill_embed : spill p K k ≫ embed p K (k+1) = differential p K k :=
  kernel.lift_ι _ _ _

theorem embed_spill : embed p K k ≫ spill p K k = 0 := by
  apply (cancel_mono (embed p K (k+1))).mp
  rw [Category.assoc,spill_embed,zero_comp]
  exact kernel.condition _

theorem sec_kernel (U : X.Etale) (s : Sec (stage p K k) U) :
    atTest (differential p K k) U s = 0 ↔
      ∃ t, atTest (embed p K k) U t = s := by
  constructor
  · intro hs
    let F := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{0} ⋙
      (CategoryTheory.evaluation _ _).obj (op U)
    have h := (ShortComplex.exact_kernel (differential p K k)).map_of_mono_of_preservesKernel F
      (show Mono (embed p K k) by infer_instance) inferInstance
    exact (ShortComplex.ab_exact_iff _).mp h _ hs
  · rintro ⟨t,rfl⟩
    exact sec_eq (kernel.condition (differential p K k)) U t

theorem sec_mem (U : X.Etale) (s : Sec (stage p K k) U) :
    atTest (differential p K k) U s = 0 ↔
      s ∈ (layer (U.hom ≫ p) K k).sections := by
  rw [← System.border_zero]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

def identify (U : X.Etale) :
    Sec (cycles p K k) U ≃+ (layer (U.hom ≫ p) K k).sections :=
  AddEquiv.ofBijective ((atTest (embed p K k) U).codRestrict _ (fun t =>
    (sec_mem p K k U _).mp ((sec_kernel p K k U _).mpr ⟨t,rfl⟩))) (by
      constructor
      · intro s t e
        exact atTest_injective (embed p K k) U (congrArg Subtype.val e)
      · intro s
        obtain ⟨t,ht⟩ := (sec_kernel p K k U _).mp ((sec_mem p K k U _).mpr s.property)
        exact ⟨t,Subtype.ext ht⟩)

theorem identify_spill (U : X.Etale) (s : Sec (stage p K k) U) :
    identify p K (k+1) U (atTest (spill p K k) U s) = (layer (U.hom ≫ p) K k).border s :=
  Subtype.ext (sec_eq (spill_embed p K k) U s)

theorem identify_res (i : V ⟶ U) (s : Sec (cycles p K k) U) :
    identify p K k V (res _ i s) =
      (testRes p K i k).global (identify p K k U s) := Subtype.ext (natural _ _ _)

end Comparison

end Jet.Analytification

end
end ConjectureE.GeometricCohomology
