import ConjectureE.GeometricCohomology.Restriction.RelativeVanishing

/-! # Local contractions and relative cochain primitives -/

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

variable {A B D : Set X}

open Support
variable {P Q R : Set X}

structure Shrink (B A : Set X) : Prop where
  le : B ⊆ A
  outer : IsOpen A
  inner : IsOpen B
  hom : ∃ y : space A, Nonempty (TopCat.Homotopy (incl le) (constant (space B) y))

theorem shrink_at (h : LocallyContractibleSpace X) (hA : IsOpen A) {x : X} (hx : x ∈ A) :
    ∃ B, Shrink B A ∧ x ∈ B := by
  obtain ⟨S,hs,hS,y,⟨H⟩⟩ := h x A (hA.mem_nhds hx)
  let i : interior S ⊆ S := interior_subset
  exact ⟨interior S,⟨i.trans hs,hA,isOpen_interior,y,
    ⟨H.comp (ContinuousMap.Homotopy.refl (incl i).hom)⟩⟩,mem_interior_iff_mem_nhds.mpr hS⟩

theorem correct_closed (ho : IsOpen A) {x : SC X K n} (hd : ZeroOn (deriv x) A) :
    ∃ y : SC X K n, ZeroOn (x-y) A ∧ deriv (cut (Support.sub A) K n y) = 0 := by
  have he : supp (deriv x) ⊆ Aᶜ := fun _ h e => hd _ e h
  obtain ⟨z,hz,h⟩ := clear_open ho he (by unfold Support.Vanishes; rw [deriv,
    show Node.Cohomology.d _ _ _ _ (deriv x) = 0 from Node.Cohomology.d_d _ _ _,map_zero])
  refine ⟨x-z,?_,?_⟩
  · rw [sub_sub_cancel]
    exact fun _ e h => hz h e
  rw [← cut_deriv,deriv_sub]
  exact h

theorem zero_sub_iff (ho : IsOpen A) {x : SC X K n} :
    ZeroOn x A ↔ ZeroOn (cut (Support.sub A) K n x) Set.univ := by
  constructor
  · intro h
    exact (h.cut _).mono fun z _ => z.property
  intro h
  have he := zero_range (sub_open ho) h
  rwa [range_sub] at he

theorem Shrink.positive (h : Shrink B A) [Nonempty B] {x : SC X K (n+1)}
    (hd : ZeroOn (deriv x) A) : ∃ y : SC X K n, ZeroOn (x-deriv y) B := by
  obtain ⟨z,hz,he⟩ := correct_closed h.outer hd
  let u : cocycles (chains (space A)) K (n+1) := ⟨_,he⟩
  obtain ⟨a,⟨H⟩⟩ := h.hom
  have hc : restrict (incl h.le) K _ (cls u) = 0 :=
    (restrict_homotopy H _).trans (constant_zero _ _ _)
  obtain ⟨w,hw⟩ := (cls_zero (cycleMap (Node.Cohomology.push (incl h.le)) (RingHom.id _) _ u)).mp hc
  change SC (space B) K n at w
  change deriv w = cut (incl h.le) K (n+1) (cut (Support.sub A) K (n+1) z) at hw
  obtain ⟨y,hy⟩ := extend_singular (emb B).injective K n w
  change cut (Support.sub B) K n y = w at hy
  refine ⟨y,(zero_sub_iff h.inner).mpr ?_⟩
  have H := (zero_sub_iff h.inner).mp (hz.mono h.le)
  rw [map_sub] at H
  rwa [map_sub,cut_deriv,hy,hw,cut_sub]

theorem Shrink.degree_zero (h : Shrink B A) {x : SC X K 0}
    (hd : ZeroOn (deriv x) A) :
    ∃ (a : space A) (u : SC (space A) K 0), deriv u = 0 ∧ ZeroOn (x-cut (constant X a) K 0 u) B := by
  obtain ⟨z,hz,he⟩ := correct_closed h.outer hd
  let u : cocycles (chains (space A)) K 0 := ⟨_,he⟩
  obtain ⟨a,⟨H⟩⟩ := h.hom
  have hc : cut (incl h.le) K 0 (cut (Support.sub A) K 0 z) =
      cut (constant (space B) a) K 0 u.val := same_zero_cochain H u
  rw [cut_sub] at hc
  refine ⟨a,u.val,he,(zero_sub_iff h.inner).mpr ?_⟩
  have e := (zero_sub_iff h.inner).mp (hz.mono h.le)
  rw [map_sub,hc] at e
  rw [map_sub,← cut_comp]
  exact e

theorem Shrink.lift (h : Shrink B A) [Nonempty B] {f : X ⟶ Y} (hf : Function.Injective f)
    {x : SC X K n} (hd : ZeroOn (deriv x) A) :
    ∃ v : SC Y K n, deriv v = 0 ∧ ZeroOn (x-cut f K n v) B := by
  cases n with
  | zero =>
    obtain ⟨a,u,hu,he⟩ := h.degree_zero hd
    exact ⟨cut (constant Y a) K 0 u,cut_closed _ hu,
      by rw [← cut_comp]; exact he⟩
  | succ n =>
    obtain ⟨y,hy⟩ := h.positive hd
    obtain ⟨z,hz⟩ := extend_singular hf K n y
    change cut f K n z = y at hz
    exact ⟨deriv z,Node.Cohomology.d_d _ _ _,by rw [cut_deriv,hz]; exact hy⟩

theorem at_point {x : SC X K 0} (h : ZeroOn x A) {z : X} (hz : z ∈ A) :
    x (simplex (Sing X) (ULift.up (constant (Domain 0) z))) = 0 := by
  obtain ⟨U,_,hu,hx⟩ := outside.mp (h _ hz)
  exact (vanishes_iff _ _).mp hx _ (fun _ => hu)

theorem Shrink.vanish (h : Shrink B A) {x : SC X K 0} (hd : ZeroOn (deriv x) A)
    (hp : RelativeOn x A P) {z : X} (hz : z ∈ B) (hz' : z ∈ P) : ZeroOn x B := by
  obtain ⟨a,u,_,he⟩ := h.degree_zero hd
  have h' := (hp.mono h.le).replace he
  let v : space P := ⟨z,hz'⟩
  have hv := at_point (A := Support.sub P ⁻¹' B) (x :=
    cut (Support.sub P) K 0 (cut (constant X a) K 0 u)) h' (z := v) hz
  let σ : (Sing (space P)) _⦋0⦌ := ULift.up (constant (Domain 0) v)
  have he' : cut (constant X a) K 0 u = 0 := by
    refine simplex_ext (P := Sing X) ?_
    intro τ
    exact (cut_apply _ _ τ).trans ((cut_apply _ u (image (Support.sub P) σ)).symm.trans
      ((cut_apply (Support.sub P) _ σ).symm.trans hv))
  rwa [he',sub_zero] at he

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
