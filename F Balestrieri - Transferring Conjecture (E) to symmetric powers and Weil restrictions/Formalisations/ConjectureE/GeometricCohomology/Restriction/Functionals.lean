import ConjectureE.GeometricCohomology.Restriction.ManifoldAtlas

/-! # Patching linear functionals on supported cocycles -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Support
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [Field K] [Field L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

variable {A B D : Set X}

variable {l : SC X K 3 →ₗ[K] K}
variable [CompactSpace X] [T2Space X]

section
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]

theorem factor (f : M →ₗ[K] N) (g : M →ₗ[K] K) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ t : N →ₗ[K] K, ∀ x, t (f x) = g x := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict f)
  obtain ⟨t,ht⟩ := (g.comp s).exists_extend
  refine ⟨t,fun x => ?_⟩
  have he : f (s (f.rangeRestrict x)) = f x :=
    congrArg Subtype.val (DFunLike.congr_fun hs _)
  have hg := h (s (f.rangeRestrict x) - x) (by rw [map_sub,he,sub_self])
  rw [map_sub,sub_eq_zero] at hg
  exact (DFunLike.congr_fun ht (f.rangeRestrict x)).trans hg

theorem merge (U V : Submodule K M) (f g : M →ₗ[K] K)
    (h : ∀ x, x ∈ U → x ∈ V → f x = g x) :
    ∃ t : M →ₗ[K] K, (∀ x ∈ U, t x = f x) ∧ ∀ x ∈ V, t x = g x := by
  let a := U.subtype.coprod V.subtype
  let b := (f.domRestrict U).coprod (g.domRestrict V)
  have hp (x : U × V) (hx : a x = 0) : b x = 0 := by
    change x.1.val + x.2.val = 0 at hx
    have hu : x.1.val ∈ V := (eq_neg_of_add_eq_zero_left hx).symm ▸ V.neg_mem x.2.property
    change f x.1.val + g x.2.val = 0
    rw [h _ x.1.property hu,← map_add,hx,map_zero]
  obtain ⟨t,ht⟩ := factor a b hp
  refine ⟨t,?_,?_⟩
  · intro x hx
    have he := ht (⟨x,hx⟩,0)
    change t (x + 0) = f x + g 0 at he
    simpa using he
  intro x hx
  have he := ht (0,⟨x,hx⟩)
  change t (0 + x) = f 0 + g x at he
  simpa using he

end

def Primitive (l : SC X K 3 →ₗ[K] K) (A : Set X) (w : SC X K 4 →ₗ[K] K) : Prop :=
  ∀ x : SC X K 3, supp x ⊆ A → w (deriv x) = l x

def Agrees (U : Set X) (w v : SC X K 4 →ₗ[K] K) : Prop :=
  ∀ x : SC X K 4, deriv x = 0 → supp x ⊆ U → w x = v x

variable {w v t : SC X K 4 →ₗ[K] K}

omit [CompactSpace X] [T2Space X] in
theorem Primitive.mono (h : Primitive l A w) (i : B ⊆ A) : Primitive l B w :=
  fun x hx => h x (hx.trans i)

omit [CompactSpace X] [T2Space X] in
theorem primitive_of_zero (l : SC X K 3 →ₗ[K] K) (hl : ∀ x : SC X K 2, l (deriv x) = 0)
    (h : Subsingleton (Hc A K 3)) :
    ∃ w, Primitive l A w := by
  let d := (Node.Cohomology.d (chains X) K 3 4).domRestrict (forms A K 3)
  obtain ⟨w,hw⟩ := factor d (l.domRestrict (forms A K 3)) (by
    intro x hx
    let y : closedForms A K 3 := ⟨x.val,hx,x.property⟩
    obtain ⟨z,_,e⟩ := (hc_zero y).mp (Subsingleton.elim _ _)
    exact (congrArg l e.symm).trans (hl z))
  exact ⟨w,fun x hx => hw ⟨x,hx⟩⟩

omit [CompactSpace X] [T2Space X] in
theorem Primitive.diff (hw : Primitive l A w) (hv : Primitive l A v) :
    ∃ f : Hc A K 4 →ₗ[K] K, ∀ x : closedForms A K 4, f (hc x) = w x.val - v x.val := by
  let p := (w-v).domRestrict (closedForms A K 4)
  have he : exactForms A K 4 ≤ LinearMap.ker p := by
    rintro _ ⟨x,rfl⟩
    change w (deriv x.val) - v (deriv x.val) = 0
    exact sub_eq_zero.mpr ((hw _ x.property).trans (hv _ x.property).symm)
  exact ⟨(exactForms A K 4).liftQ p he,fun _ => rfl⟩

theorem Agrees.union (a : Atlas X) (hA : IsOpen A) (hB : IsOpen B)
    (h : Agrees A w v) (g : Agrees B w v) : Agrees (A ∪ B) w v := by
  intro x hd hx
  obtain ⟨y,z,hy,hz,hdy,hdz,rfl⟩ := split_closed hA hB
    (a.high (hA.inter hB) K 0) hx hd
  rw [map_add,map_add,h y hdy hy,g z hdz hz]

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
