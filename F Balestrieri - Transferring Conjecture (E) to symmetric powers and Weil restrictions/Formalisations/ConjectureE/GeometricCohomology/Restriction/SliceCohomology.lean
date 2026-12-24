import ConjectureE.GeometricCohomology.Restriction.ConnectedTube

/-! # Degree-one exactness along families of open slices -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Weak
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

open Support

namespace Tube
variable {M N : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    {Ω : Set (M × N)} {I : Set M} {J : Set N} {z : M} {b : N}

variable {V : Set N} {x : SC (space Ω) K 1} {u : space Ω → K}

omit [NormedSpace ℝ M] [NormedSpace ℝ N] in
theorem compatible_box (h : ∀ b ∈ J, (z,b) ∈ Ω) (i : I ×ˢ V ⊆ Ω)
    (j : V ⊆ J) (hz : z ∈ I) [PathConnectedSpace I] [ContractibleSpace V]
    (hx : deriv x = 0)
    (hu : Potential (cut (row h) K 1 x) (u ∘ row h))
    (hv : ∀ b ∈ J, Potential (cut (vert Ω b) K 1 x) (u ∘ vert Ω b)) :
    Potential (cut (box i) K 1 x) (u ∘ box i) := by
  obtain ⟨w,hw⟩ := box_potential i hx (fun b hb => ⟨_,hv b (j hb)⟩)
  let a : I := ⟨z,hz⟩
  let g : space V ⟶ prod I V := TopCat.ofHom ⟨fun b => (a,b),continuous_const.prodMk continuous_id⟩
  let f (b : V) : space I ⟶ prod I V :=
    TopCat.ofHom ⟨fun y => (y,b),continuous_id.prodMk continuous_const⟩
  have hg : Potential (cut g K 1 (cut (box i) K 1 x)) ((u ∘ box i) ∘ g) := by
    have H := hu.pull (incl j)
    rw [← cut_comp] at H ⊢
    exact H
  have hf (b : V) : Potential (cut (f b) K 1 (cut (box i) K 1 x)) ((u ∘ box i) ∘ f b) := by
    let l : I ⊆ slice Ω b.val := fun _ h => i ⟨h,b.property⟩
    have H := (hv _ (j b.property)).pull (incl l)
    rw [← cut_comp] at H ⊢
    exact H
  let b := Classical.arbitrary V
  let t := u (box i (a,b)) - w (a,b)
  have he : u ∘ box i = fun p => w p + t := by
    funext p
    rw [add_comm,← sub_eq_iff_eq_add]
    exact ((hf p.2).diff (hw.pull _) p.1 a).trans (hg.diff (hw.pull _) p.2 b)
  rw [he]
  exact hw.shift _

omit [NormedSpace ℝ M] [NormedSpace ℝ N] in
theorem potential_sections (h : ∀ b ∈ J, (z,b) ∈ Ω) (hp : ∀ y ∈ Ω, y.2 ∈ J)
    (hc : ∀ b ∈ J, GoodPair (Y := TopCat.of M) (slice Ω b) K)
    [ContractibleSpace J] (hx : deriv x = 0) :
    ∃ u : space Ω → K, Potential (cut (row h) K 1 x) (u ∘ row h) ∧
      ∀ b ∈ J, Potential (cut (vert Ω b) K 1 x) (u ∘ vert Ω b) := by
  obtain ⟨w,hw⟩ := potential (cut_closed (row h) hx) (contractible_zero _ K 0)
  have he (b : J) : ∃ v, Potential (cut (vert Ω b.val) K 1 x) v ∧
      v ⟨z,h _ b.property⟩ = w b := by
    obtain ⟨v,hv⟩ := potential (cut_closed (vert Ω b.val) hx) (hc _ b.property).2
    exact hv.prescribe _ _
  choose v hv he using he
  let u (p : space Ω) := v ⟨p.val.2,hp _ p.property⟩ ⟨p.val.1,p.property⟩
  have hu : u ∘ row h = w := funext he
  exact ⟨u,by rw [hu]; exact hw,fun b hb => hv ⟨b,hb⟩⟩

/-- An open family of path connected slices with H¹ zero has H¹ zero
over a contractible base when there is a constant section. No local
triviality of the projection is required. -/
theorem good (ho : IsOpen Ω) (hj : IsOpen J) [ContractibleSpace J]
    (h : ∀ b ∈ J, (z,b) ∈ Ω) (hp : ∀ y ∈ Ω, y.2 ∈ J)
    (hc : ∀ b ∈ J, GoodPair (Y := TopCat.of M) (slice Ω b) K) :
    GoodPair (Y := TopCat.of (M × N)) Ω K := by
  refine ⟨slice_connected inferInstance h hp (fun b hb => (hc b hb).1),?_⟩
  apply one_zero_of_local
  intro x hx
  obtain ⟨u,hu,hv⟩ := potential_sections h hp hc hx
  refine ⟨u,fun p => ?_⟩
  have hb := hp _ p.property
  haveI := (hc _ hb).1
  have he : JoinedIn (slice Ω p.val.2) p.val.1 z :=
    (joinedIn_iff_joined (show p.val.1 ∈ slice Ω p.val.2 from p.property) (h _ hb)).mpr (PathConnectedSpace.joined _ _)
  obtain ⟨U,V,hU,hV,hu',hz,hv',j,i,h₁,h₂⟩ := neighborhood ho hj hb he
  exact ⟨prod U V,box i,box_open ho hU hV i,⟨(⟨_,hu'⟩,⟨_,hv'⟩),rfl⟩,
    compatible_box h i j hz hx hu hv⟩

end Tube
end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
