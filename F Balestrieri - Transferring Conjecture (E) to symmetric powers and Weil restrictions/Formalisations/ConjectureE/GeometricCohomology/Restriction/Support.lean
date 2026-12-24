import ConjectureE.GeometricCohomology.Restriction.FiniteHomology

/-! # Supports of singular cochains -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Support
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

def sub (A : Set X) : space A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

theorem emb (A : Set X) : Topology.IsEmbedding (sub A) := Topology.IsEmbedding.subtypeVal

theorem range_sub (A : Set X) : Set.range (sub A) = A := Subtype.range_coe

theorem sub_open (hA : IsOpen A) : Topology.IsOpenEmbedding (sub A) :=
  ⟨emb A,by rw [range_sub]; exact hA⟩

theorem cut_sub (h : A ⊆ B) (x : SC X K n) :
    cut (incl h) K n (cut (sub B) K n x) = cut (sub A) K n x := by
  rw [← cut_comp]
  rfl

def Vanishes (x : SC X K n) (A : Set X) : Prop := cut (sub A) K n x = 0

theorem vanishes_iff (x : SC X K n) (A : Set X) :
    Vanishes x A ↔ ∀ σ, Inside A σ → x (simplex (Sing X) σ) = 0 := by
  rw [Vanishes,cut_zero_iff (emb A),range_sub]

theorem Vanishes.mono {x : SC X K n} (h : Vanishes x A) (i : B ⊆ A) : Vanishes x B := by
  unfold Vanishes at *
  rw [← cut_sub i,h,map_zero]

theorem Vanishes.deriv {x : SC X K n} (h : Vanishes x A) : Vanishes (deriv x) A := by
  unfold Vanishes at *
  rw [cut_deriv,h]
  exact map_zero _

theorem Vanishes.add {x y : SC X K n} (h : Vanishes x A) (g : Vanishes y B) :
    Vanishes (x+y) (A ∩ B) := by
  unfold Vanishes
  rw [map_add,show cut (sub (A ∩ B)) K n x = 0 from h.mono Set.inter_subset_left,
    show cut (sub (A ∩ B)) K n y = 0 from g.mono Set.inter_subset_right,add_zero]

/-- Support of the germ of a singular cochain. This support is sensitive
only to arbitrarily small simplices through a neighborhood of each point. -/
def supp (x : SC X K n) : Set X :=
  {z | ¬ ∃ U, IsOpen U ∧ z ∈ U ∧ Vanishes x U}

theorem outside {x : SC X K n} {z : X} :
    z ∉ supp x ↔ ∃ U, IsOpen U ∧ z ∈ U ∧ Vanishes x U := not_not

theorem closed (x : SC X K n) : IsClosed (supp x) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨U,hU,hu,h⟩ := outside.mp hz
  exact ⟨U,fun _ hy => outside.mpr ⟨U,hU,hy,h⟩,hU,hu⟩

theorem supp_zero : supp (0 : SC X K n) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z => outside.mpr ?_
  exact ⟨Set.univ,isOpen_univ,Set.mem_univ _,map_zero _⟩

theorem supp_add (x y : SC X K n) : supp (x+y) ⊆ supp x ∪ supp y := by
  intro z hz
  by_contra e
  obtain ⟨U,hU,hu,a⟩ := outside.mp (fun h => e (.inl h))
  obtain ⟨V,hV,hv,b⟩ := outside.mp (fun h => e (.inr h))
  exact hz ⟨_,hU.inter hV,⟨hu,hv⟩,a.add b⟩

theorem supp_smul (t : K) (x : SC X K n) : supp (t • x) ⊆ supp x := by
  intro z hz
  by_contra e
  obtain ⟨U,hU,hu,a⟩ := outside.mp e
  refine hz ⟨U,hU,hu,?_⟩
  unfold Vanishes at *
  rw [map_smul,a,smul_zero]

theorem supp_sub (x y : SC X K n) : supp (x-y) ⊆ supp x ∪ supp y := by
  rw [sub_eq_add_neg,← neg_one_smul K y]
  exact (supp_add _ _).trans (Set.union_subset_union Set.Subset.rfl (supp_smul _ _))

theorem supp_deriv (x : SC X K n) : supp (deriv x) ⊆ supp x := by
  intro z hz
  by_contra e
  obtain ⟨U,hU,hu,a⟩ := outside.mp e
  exact hz ⟨U,hU,hu,a.deriv⟩

theorem Vanishes.supp_subset {x : SC X K n} (h : Vanishes x A) (ha : IsOpen A) :
    supp x ⊆ Aᶜ := fun _ hz hx => hz ⟨A,ha,hx,h⟩

theorem supp_of_compl {x : SC X K n} (h : Vanishes x Aᶜ) (ha : IsClosed A) :
    supp x ⊆ A := by simpa only [compl_compl] using h.supp_subset ha.isOpen_compl

/-- Decompose a cochain over an open cover of its support. All
coefficients of simplices in the intersection are retained on just one
side. -/
theorem split [NormalSpace X] (hA : IsOpen A) (hB : IsOpen B)
    {x : SC X K n} (hx : supp x ⊆ A ∪ B) :
    ∃ a b : SC X K n, supp a ⊆ A ∧ supp b ⊆ B ∧ a + b = x := by
  classical
  obtain ⟨U,hU,hu,h⟩ := normal_exists_closure_subset ((closed x).sdiff hB) hA
    (fun z hz => (hx hz.1).resolve_right hz.2)
  let a : SC X K n := assign (Sing X) (fun σ => if Inside U σ then x (simplex (Sing X) σ) else 0)
  have he (σ : (Sing X) _⦋n⦌) : a (simplex (Sing X) σ) =
      if Inside U σ then x (simplex (Sing X) σ) else 0 := assign_simplex _ _ _
  refine ⟨a,x-a,?_,?_,add_sub_cancel _ _⟩
  · apply Set.Subset.trans _ h
    apply supp_of_compl _ isClosed_closure
    apply (vanishes_iff _ _).mpr
    intro σ hσ
    rw [he,if_neg]
    exact fun e => hσ (vertices n 0) (subset_closure (e _))
  intro z hz
  by_contra e
  have ha : z ∈ supp x := by
    by_contra g
    obtain ⟨V,hV,hv,h'⟩ := outside.mp g
    refine hz ⟨V,hV,hv,(vanishes_iff _ _).mpr ?_⟩
    intro σ hσ
    rw [LinearMap.sub_apply,he,(vanishes_iff _ _).mp h' σ hσ,ite_self,sub_zero]
  refine hz ⟨U,hU,hu ⟨ha,e⟩,(vanishes_iff _ _).mpr ?_⟩
  intro σ hσ
  rw [LinearMap.sub_apply,he,if_pos hσ,sub_self]

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
