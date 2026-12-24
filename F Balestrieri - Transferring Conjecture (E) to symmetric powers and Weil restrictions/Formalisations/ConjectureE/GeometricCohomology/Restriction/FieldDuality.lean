import ConjectureE.GeometricCohomology.Restriction.PrescribedPrimitives

/-! # Global primitives for degree three on a four-manifold -/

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

variable {l : SC X K 3 →ₗ[K] K} {z : PointCycle X K}
    {w v : SC X K 4 →ₗ[K] K} {g : X → K}
    [CompactSpace X] [T2Space X]

omit [CompactSpace X] [T2Space X] in
theorem Atlas.finite_cover (a : Atlas X) (hA : IsOpen A) (hs : IsCompact B) (i : B ⊆ A)
    {P : Set X → Prop} (empty : P ∅)
    (union : ∀ {U V}, IsOpen U → IsOpen V → P U → P V → P (U ∪ V))
    (chart : ∀ {U}, Chart U → U ⊆ A → P U) :
    ∃ V, B ⊆ V ∧ V ⊆ A ∧ IsOpen V ∧ P V := by
  refine hs.induction_on (p := fun D => ∃ V, D ⊆ V ∧ V ⊆ A ∧ IsOpen V ∧ P V)
    ⟨∅,Set.Subset.rfl,Set.empty_subset _,isOpen_empty,empty⟩ ?_ ?_ ?_
  · rintro U V h ⟨W,hw,he,hW,p⟩
    exact ⟨W,h.trans hw,he,hW,p⟩
  · rintro U V ⟨C,hc,e,hC,p⟩ ⟨D,hd,f,hD,q⟩
    exact ⟨_,Set.union_subset_union hc hd,Set.union_subset e f,hC.union hD,union hC hD p q⟩
  intro x hx
  obtain ⟨U,hu,hx,he⟩ := a x _ hA (i hx)
  exact ⟨U,nhdsWithin_le_nhds (hu.opened.mem_nhds hx),U,Set.Subset.rfl,he,hu.opened,chart hu he⟩

theorem Oriented.agree_open (a : Atlas X) (h : Oriented z) (hu : IsOpen A)
    (hw : Primitive l A w) (hv : Primitive l A v)
    (he : ∀ x ∈ A, w (z x).val = v (z x).val) : Agrees A w v := by
  have hb : Agrees (∅ : Set X) w v := by
    intro x hd hx
    haveI := empty X K 3
    let y : closedForms (∅ : Set X) K 4 := ⟨x,hd,hx⟩
    obtain ⟨t,ht,dt⟩ := (hc_zero y).mp (Subsingleton.elim _ _)
    change deriv t = x at dt
    have i := ht.trans (Set.empty_subset A)
    rw [← dt,hw _ i,hv _ i]
  intro x hd hx
  obtain ⟨_,i,_,_,hp⟩ := a.finite_cover hu (closed x).isCompact hx (P := fun B => Agrees B w v)
    hb (fun hU hV u v => Agrees.union a hU hV u v)
    (fun hU i => h.agree hU (hw.mono i) (hv.mono i) fun x hx => he x (i hx))
  exact hp x hd i

def Prescribed (l : SC X K 3 →ₗ[K] K) (z : PointCycle X K) (g : X → K) (A : Set X) : Prop :=
  ∃ w, Primitive l A w ∧ ∀ x ∈ A, w (z x).val = g x

theorem Prescribed.union (a : Atlas X) (h : Oriented z) (hu : IsOpen A) (hv : IsOpen B)
    (pa : Prescribed l z g A) (pb : Prescribed l z g B) : Prescribed l z g (A ∪ B) := by
  obtain ⟨w,hw,h₁⟩ := pa
  obtain ⟨v,hv',h₂⟩ := pb
  have he := h.agree_open a (hu.inter hv) (hw.mono Set.inter_subset_left)
    (hv'.mono Set.inter_subset_right) (fun x hx => (h₁ x hx.1).trans (h₂ x hx.2).symm)
  obtain ⟨t,ht,ht'⟩ := merge (closedForms A K 4) (closedForms B K 4) w v
    (fun x ha hb => he _ ha.1 (Set.subset_inter ha.2 hb.2))
  refine ⟨t,?_,?_⟩
  · intro x hx
    obtain ⟨y,r,hy,hr,rfl⟩ := split hu hv hx
    have hy' : deriv y ∈ closedForms A K 4 :=
      ⟨Node.Cohomology.d_d y _ _,(supp_deriv y).trans hy⟩
    have hr' : deriv r ∈ closedForms B K 4 :=
      ⟨Node.Cohomology.d_d r _ _,(supp_deriv r).trans hr⟩
    rw [show deriv (y+r) = deriv y + deriv r from map_add _ _ _,map_add,ht _ hy',
      ht' _ hr',hw _ hy,hv' _ hr,map_add]
  rintro x (hx|hx)
  · exact (ht _ (atPoint hx z).property).trans (h₁ x hx)
  exact (ht' _ (atPoint hx z).property).trans (h₂ x hx)

theorem Oriented.global (a : Atlas X) [Subsingleton (integral X 1)] (h : Oriented z)
    (l : SC X K 3 →ₗ[K] K) (hl : ∀ x : SC X K 2, l (deriv x) = 0) :
    ∃ t : SC X K 4 →ₗ[K] K, ∀ x, t (deriv x) = l x := by
  obtain ⟨g,hg⟩ := h.local a l hl
  obtain ⟨w,hw⟩ := primitive_of_zero (A := ∅) l hl (empty X K 2)
  have he : Prescribed l z g ∅ := ⟨w,hw,fun _ e => False.elim e⟩
  obtain ⟨U,hu,_,_,t,ht,_⟩ := a.finite_cover isOpen_univ isCompact_univ Set.Subset.rfl
    (P := Prescribed l z g) he (fun hu hv p q => Prescribed.union a h hu hv p q)
    (fun hx _ => hg _ hx)
  exact ⟨t,fun x => ht x ((Set.subset_univ _).trans hu)⟩

/-- The degree-one/three vanishing consequence of Poincaré duality.
The orientation and the corrections to the local linear primitives are
both produced from the vanishing of first integral homology. -/
theorem poincare_one_three (a : Atlas X) [Subsingleton (integral X 1)]
    (K : Type) [Field K] : Subsingleton (Singular X K 3) := by
  obtain ⟨z,hz⟩ := orientation a K
  change Oriented z at hz
  have he (u : Singular X K 3) : u = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro f
    obtain ⟨l,hl⟩ := (f.comp (boundaries (chains X) K 3).mkQ).exists_extend
    have hg (x : cocycles (chains X) K 3) : l x.val = f (cls x) := DFunLike.congr_fun hl _
    have hb (x : SC X K 2) : l (deriv x) = 0 := by
      let y : cocycles (chains X) K 3 := ⟨deriv x,Node.Cohomology.d_d x _ _⟩
      exact (hg y).trans (by rw [(cls_zero y).mpr ⟨x,rfl⟩,map_zero])
    obtain ⟨t,ht⟩ := hz.global a l hb
    obtain ⟨x,rfl⟩ := (boundaries _ _ _).mkQ_surjective u
    exact (hg x).symm.trans ((ht x.val).symm.trans (by
      rw [show deriv x.val = 0 from x.property,map_zero]))
  exact ⟨fun u v => (he u).trans (he v).symm⟩

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
