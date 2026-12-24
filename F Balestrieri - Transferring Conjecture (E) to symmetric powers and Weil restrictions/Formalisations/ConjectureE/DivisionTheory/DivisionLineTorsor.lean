import ConjectureE.DivisionTheory.DivisionLineTest

/-! # Galois descent of normalized line classes on a torsor -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory.Division
open Hypersurface Infinitesimal ProjectiveSpace SheafLift
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.AffineCover
open CategoryTheory.Abelian Opposite
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

variable {X Y : Scheme.{0}} {R A : Type} [CommRing R] [CommRing A]
    {k E F : Type} [Field k] [Field E] [Field F] {m n r : ℕ}
local notation "pt" K:arg => Spec (CommRingCat.of K)

open SheafLift.RootTrace SheafLift.LowDegree SheafLift.LowDegree.Nearby SheafLift.SliceTest
open GeometricCohomology.Jet.Analytification.Comparison
attribute [local instance] direct_right direct_additive inverse_additive inverse_left
local notation "G" => multiplicativeGroup
variable {U T : X.Etale} {V W : Y.Etale}

theorem line_field (E : Type) [Field E] : Subsingleton (Pic.H (pt E)) := by
  suffices h : ∀ c : Pic.H (pt E), c = 0 from ⟨fun a b => (h a).trans (h b).symm⟩
  intro c
  obtain ⟨z,rfl⟩ := Pic.onto c
  obtain ⟨A,t,_⟩ := Pic.Frame.near z (IsLocalRing.closedPoint E)
  have hr : Set.range (𝟙 (pt E)) ⊆ Set.range A.test.hom := by
    intro x _
    have ex (a b : pt E) : a = b := Subsingleton.elim ..
    exact ⟨t,ex _ _⟩
  let l := IsOpenImmersion.lift A.test.hom (𝟙 (pt E)) hr
  have e : l ≫ A.test.hom = 𝟙 (pt E) := IsOpenImmersion.lift_fac ..
  have h := Pic.restrict_zero (U := A.test) (z := z) ⟨A.lift,A.eq⟩
  have he := congrArg (cohomologicalPullback l 1) h
  rw [← cohomologicalPullback_comp,e,map_zero] at he
  erw [cohomologicalPullback_id (pt E)] at he
  exact he

abbrev imageTest (U : X.Etale) : Sec (nextObj (G X)) U →+ Sec (one (G X)) U :=
  atTest (Injective.ι _) U

theorem image_res (a : T ⟶ U) (x : Sec (nextObj (G X)) U) :
    imageTest T (res _ a x) = res _ a (imageTest U x) := natural _ _ _

theorem image_lift (x : Sec (nextObj (G X)) U) :
    lineTest U x = 0 ↔ ∃ z, atTest (step (G X)) U z = imageTest U x := by
  rw [lineTest_zero]
  exact ⟨fun ⟨z,h⟩ => ⟨z,congrArg (imageTest U) h⟩,
    fun ⟨z,h⟩ => ⟨z,atTest_injective (Injective.ι _) U h⟩⟩

theorem step_lift [Subsingleton (Pic.H U.left)] {x : Sec (one (G X)) U}
    (h : atTest (last (G X)) _ x = 0) : ∃ z, atTest (step (G X)) U z = x := by
  obtain ⟨u,hu⟩ := exact_at (nextObj (G X)) U x h
  rw [← hu]
  exact (image_lift u).mp (Subsingleton.elim _ _)

variable {Γ₀ : Type} [Group Γ₀] {r : Γ₀ → (T ⟶ T)} {s : Γ₀ → (V ⟶ V)}
    {a : T ⟶ U} {b : V ⟶ W}
    (t : Torsor a r) (v : Torsor b s) (f : ChainMap (G X) T (G Y) V)
    (hf : Function.Bijective f.coeff) (sq : ∀ g, f.Square f (r g) (s g))

include t v hf sq in
theorem line_injective [Subsingleton (Pic.H W.left)] (d : ChainMap (G X) U (G Y) W)
    (l : f.Square d a b) : Function.Injective (cohomologicalPullback a.left 1) := by
  intro x y he
  apply sub_eq_zero.mp
  rw [← sub_eq_zero,← map_sub] at he
  generalize x - y = z at he ⊢
  obtain ⟨u,rfl⟩ := lineTest_surjective U z
  rw [lineTest_restrict,image_lift,image_res] at he
  obtain ⟨w,hw⟩ := step_lift (x := d.first (imageTest U u))
    (by rw [← d.last_comm,show atTest (last (G X)) U (imageTest U u) = 0 from proj_zero _ _ _,map_zero])
  obtain ⟨c,hc,he⟩ := f.hits hf.2 (res _ b w) (by rw [natural,hw,l.first]) he
  have fixed (g : Γ₀) : res _ (r g) c = c := by
    apply f.joint_injective hf.1
    · rw [natural,hc,res_comp,t.over]
    rw [(sq g).zero,he,res_comp,v.over]
  obtain ⟨z,hz⟩ := t.fixed _ fixed
  haveI := t.surj
  exact (image_lift u).mpr ⟨z,res_injective _ a (by rw [← natural,hz,hc])⟩

end
end ConjectureE.DivisionTheory.Division
