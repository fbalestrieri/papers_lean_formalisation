import ConjectureE.BrauerGeometry.ProductLeray

/-! # The binary product formula with vanishing fibre characters -/

open CategoryTheory TopologicalSpace Topology Filter
namespace ConjectureE.BrauerGeometry.Ordered.Topological
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.BundleLeray
open Direct Cohomology Excision
open Subdivision hiding sub
open scoped Simplicial
open Lefschetz.Support (sub emb range_sub cut_sub Vanishes vanishes_iff)
open CategoryTheory.Limits AlgebraicTopology
attribute [local instance high] Submodule.module Submodule.Quotient.module

variable {X Y B C : TopCat.{0}} {f : X ⟶ B} {s : B ⟶ X}
    {K : Type} [CommRing K] {n r : ℕ}

abbrev pair (X Y : TopCat.{0}) := TopCat.of (X × Y)
abbrev left (X Y : TopCat.{0}) : pair X Y ⟶ X := TopCat.ofHom ⟨Prod.fst,continuous_fst⟩
abbrev right (X Y : TopCat.{0}) : pair X Y ⟶ Y := TopCat.ofHom ⟨Prod.snd,continuous_snd⟩

abbrev horiz (X : TopCat.{0}) (y : Y) : X ⟶ pair X Y :=
  TopCat.ofHom ⟨fun x => (x,y),continuous_id.prodMk continuous_const⟩

abbrev vert (x : X) (Y : TopCat.{0}) : Y ⟶ pair X Y :=
  TopCat.ofHom ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩

theorem trivial_fibration (X Y : TopCat.{0}) : LocalProduct (left X Y) := by
  let e : Direct.over (left X Y) Set.univ ≃ₜ ↥(Set.univ : Set X) × Y :=
    { toFun := fun z => (⟨z.val.1,trivial⟩,z.val.2)
      invFun := fun z => ⟨(z.1.val,z.2),trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
      continuous_invFun := (continuous_fst.subtype_val.prodMk continuous_snd).subtype_mk _ }
  exact fun _ => ⟨Set.univ,isOpen_univ,trivial,Y,e,fun _ => rfl⟩

abbrev identify (x : X) (Y : TopCat.{0}) : Y ⟶ fibre (left X Y) x :=
  TopCat.ofHom ⟨fun y => ⟨(x,y),rfl⟩,(vert x Y).hom.continuous.subtype_mk _⟩

theorem identify_onto (x : X) (Y : TopCat.{0}) : Function.Surjective (identify x Y) := by
  intro z
  exact ⟨z.val.2,Subtype.ext (Prod.ext (show z.val.1 = x from z.property).symm rfl)⟩

theorem identify_injective (x : X) (Y : TopCat.{0}) (K : Type) [CommRing K] (r : ℕ) :
    Function.Injective (restrict (identify x Y) K r) := by
  let j := atFibre (left X Y) x ≫ right X Y
  have H : j ≫ identify x Y = 𝟙 _ := TopCat.ext fun z =>
    Subtype.ext (Prod.ext (show z.val.1 = x from z.property).symm rfl)
  intro u v h
  have e := congrArg (restrict j K r) h
  rwa [← restrict_comp,← restrict_comp,H,restrict_id,restrict_id] at e

theorem same [PathConnectedSpace X] (x z : X) (Y : TopCat.{0}) (u : Singular (pair X Y) K r) :
    restrict (vert x Y) K r u = restrict (vert z Y) K r u := by
  let γ := PathConnectedSpace.somePath x z
  let H : TopCat.Homotopy (vert x Y) (vert z Y) :=
    ⟨⟨fun v => (γ v.1,v.2),(γ.continuous.comp continuous_fst).prodMk continuous_snd⟩,
      fun y => Prod.ext γ.source rfl,fun y => Prod.ext γ.target rfl⟩
  exact restrict_homotopy H u

theorem decomposition [StronglyLocallyContractibleSpace X] [PathConnectedSpace X]
    [PathConnectedSpace Y] (x : X) (y : Y) (hz : Subsingleton (Singular Y K 1))
    (hr : 0 < r) (hr' : r ≤ 2) (u : Singular (pair X Y) K r) :
    u = restrict (left X Y) K r (restrict (horiz X y) K r u) +
        restrict (right X Y) K r (restrict (vert x Y) K r u) := by
  let f := left X Y
  let g := right X Y
  let s := horiz X y
  let v := restrict (vert x Y) K r u
  have hs : s ≫ f = 𝟙 X := rfl
  have hc : ∀ b, PathConnectedSpace (fibre f b) :=
    fun b => (identify_onto b Y).pathConnectedSpace (identify b Y).hom.continuous
  have h₁ : ∀ b, Subsingleton (Singular (fibre f b) K 1) :=
    fun b => (identify_injective b Y K 1).subsingleton
  have H (b : X) : restrict (atFibre f b) K r (u - restrict g K r v) = 0 := by
    apply identify_injective b Y K r
    rw [map_zero,← restrict_comp,map_sub,← restrict_comp]
    have h : (identify b Y ≫ atFibre f b) ≫ g = 𝟙 Y := rfl
    rw [h,restrict_id]
    exact sub_eq_zero.mpr (same b x Y u)
  have he : restrict (s ≫ g) K r v = 0 := by
    cases r with
    | zero => omega
    | succ r => exact constant_zero X y v
  have e := descend_low hs (trivial_fibration X Y) hc h₁ x hr hr' _ H
  rw [map_sub,← restrict_comp s g,he,sub_zero] at e
  exact sub_eq_iff_eq_add.mp e

abbrev graph (w : X ⟶ Y) : X ⟶ pair X Y :=
  TopCat.ofHom ⟨fun z => (z,w z),continuous_id.prodMk w.hom.continuous⟩

theorem graph_decomposition [StronglyLocallyContractibleSpace X] [PathConnectedSpace X]
    [PathConnectedSpace Y] (x : X) (y : Y) (hz : Subsingleton (Singular Y K 1))
    (hr : 0 < r) (hr' : r ≤ 2) (u : Singular X K r) (w : X ⟶ Y) (β : pair X Y ⟶ X) :
    restrict (graph w ≫ β) K r u = restrict (horiz X y ≫ β) K r u +
      restrict w K r (restrict (vert x Y ≫ β) K r u) := by
  have H := congrArg (restrict (graph w) K r) (decomposition x y hz hr hr' (restrict β K r u))
  rw [map_add,← restrict_comp (graph w) (left X Y),← restrict_comp (graph w) (right X Y),
    show graph w ≫ left X Y = 𝟙 X from rfl,show graph w ≫ right X Y = w from rfl,
    restrict_id] at H
  rw [restrict_comp,restrict_comp (horiz ..),restrict_comp (vert ..)]
  exact H

end
end ConjectureE.BrauerGeometry.Ordered.Topological
