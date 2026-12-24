import ConjectureE.SymmetricModels.DiscBranches
import ConjectureE.SymmetricModels.DiscCodes

/-! # The action of the two trait automorphisms on the distinct generic points -/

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

open BrauerGeometry.Trace
open scoped PowerSeries
namespace Arcs
variable {F : Type} [Field F] [Algebra k F]

open PowerSeries

attribute [local instance] series_zero

theorem generic_change (σ : F⟦X⟧ ≃ₐ[k] F⟦X⟧) :
    spec (extend (SeriesField F) σ).toAlgHom.toRingHom ≫
      spec (algebraMap F⟦X⟧ (SeriesField F)) =
    spec (algebraMap F⟦X⟧ (SeriesField F)) ≫ spec σ.toAlgHom.toRingHom := by
  rw [spec_comp,spec_comp]
  exact congrArg spec (RingHom.ext (fun a => extend_val σ a))

theorem turn_scalar (a : F) : turn k F (algebraMap F (SeriesField F) a) =
    algebraMap F (SeriesField F) a := by
  unfold turn
  rw [IsScalarTower.algebraMap_apply F F⟦X⟧ (SeriesField F),extend_val]
  exact congrArg (algebraMap F⟦X⟧ (SeriesField F)) (scale_constant _ _)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι} {β : Equiv.Perm ι}

def Second (i j : ι) (β : Equiv.Perm ι) : Prop :=
  β = 1 ∨ ∃ l m, β = Equiv.swap l m ∧ l ≠ m ∧ l ≠ i ∧ l ≠ j ∧ m ≠ i ∧ m ≠ j

omit [Fintype ι] in
theorem Second.fixed (h : Second i j β) : β i = i ∧ β j = j := by
  rcases h with rfl | ⟨l,m,rfl,_,a,b,c,d⟩
  · exact ⟨rfl,rfl⟩
  exact ⟨Equiv.swap_apply_of_ne_of_ne a.symm c.symm,Equiv.swap_apply_of_ne_of_ne b.symm d.symm⟩

theorem actions [CharZero F] (h : Constants k F) {p : X ⟶ space F}
    {x : space F ⟶ X} (a : Based p x) (hij : i ≠ j) (hβ : Second i j β) :
    ∃ b : ι → (space (two h).outer.E ⟶ X),
      Function.Injective b ∧
      (∀ l, b l ≫ p = spec (algebraMap F (SeriesField (SeriesField F)))) ∧
      (∀ l, spec (two h).outer.τ.toAlgHom.toRingHom ≫ b l = b (Equiv.swap i j l)) ∧
      ∀ l, spec (two h).υ.toAlgHom.toRingHom ≫ b l = b (β l) := by
  obtain ⟨w,hw,hw'⟩ := codes (k := k) (F := F) β (by
    rcases hβ with rfl | ⟨s,t,rfl,hst,_⟩
    · exact .inl rfl
    exact .inr ⟨s,t,rfl,hst⟩)
  let c := algebraMap F (SeriesField F)
  let y := spec (algebraMap (SeriesField F)⟦X⟧ (SeriesField (SeriesField F)))
  let b (l : ι) := y ≫ a.path c i j w l
  refine ⟨b,a.path_distinct c i j w hw,?_,?_,?_⟩
  · intro l
    rw [show b l = _ from rfl,Category.assoc,Based.path_over]
    unfold y c
    rw [spec_comp,← RingHom.comp_assoc,← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  · intro l
    change spec (extend (SeriesField (SeriesField F)) (sign k (SeriesField F))).toAlgHom.toRingHom ≫
      y ≫ a.path c i j w l = y ≫ a.path c i j w _
    rw [←Category.assoc,generic_change,Category.assoc]
    exact congrArg (y ≫ ·) (a.path_sign c i j w l hij)
  intro l
  change spec (extend (SeriesField (SeriesField F)) (innerSign k F)).toAlgHom.toRingHom ≫
    y ≫ a.path c i j w l = y ≫ a.path c i j w _
  rw [←Category.assoc,generic_change,Category.assoc]
  exact congrArg (y ≫ ·) (a.path_change c i j w l hβ.fixed.1 hβ.fixed.2
    (turn k F).toAlgHom.toRingHom hw' turn_scalar)

end Arcs
end
end ConjectureE.Symmetric
