import ConjectureE.GeometricCohomology.Restriction.RelativeGerms

/-! # Partitions of supports respecting a subspace -/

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

def Part (x y : SC X K n) : Prop :=
  ∀ σ, y (simplex (Sing X) σ) = x (simplex (Sing X) σ) ∨ y (simplex (Sing X) σ) = 0

theorem Part.cut {x y : SC X K n} (h : Part x y) (f : Y ⟶ X) :
    Part (cut f K n x) (cut f K n y) := by
  intro σ
  have a := cut_apply f y σ
  have b := cut_apply f x σ
  exact (h (image f σ)).imp (fun he => (a.trans he).trans b.symm) a.trans

theorem Part.support {x y : SC X K n} (h : Part x y) : supp y ⊆ supp x := by
  intro z hz
  by_contra e
  obtain ⟨U,hU,hu,hx⟩ := outside.mp e
  refine hz ⟨U,hU,hu,(vanishes_iff _ _).mpr ?_⟩
  intro σ hσ
  exact (h σ).elim (fun h => h.trans ((vanishes_iff _ _).mp hx σ hσ)) id

theorem Part.relative {x y : SC X K n} (h : Part x y)
    (hx : RelativeOn x A P) : RelativeOn y A P :=
  fun z hz e => hx z hz ((h.cut _).support e)

theorem Part.residual {x y : SC X K n} (h : Part x y) : Part x (x-y) := by
  intro σ
  rw [LinearMap.sub_apply]
  rcases h σ with e|e
  · exact .inr (by rw [e,sub_self])
  exact .inl (by rw [e,sub_zero])

theorem split_away [NormalSpace X] (hA : IsClosed A) (hB : IsClosed B)
    {x : SC X K n} (e : ZeroOn x (A ∩ B)) :
    ∃ a b : SC X K n, a+b = x ∧ Part x a ∧ Part x b ∧ ZeroOn a A ∧ ZeroOn b B := by
  classical
  have he : supp x ∩ B ⊆ Aᶜ := fun z hz h => e z ⟨h,hz.2⟩ hz.1
  obtain ⟨U,hU,hu,h⟩ := normal_exists_closure_subset ((closed x).inter hB) hA.isOpen_compl he
  let a : SC X K n := assign (Sing X) (fun σ => if Inside U σ then x (simplex (Sing X) σ) else 0)
  have hc (σ : (Sing X) _⦋n⦌) : a (simplex (Sing X) σ) =
      if Inside U σ then x (simplex (Sing X) σ) else 0 := assign_simplex _ _ _
  have ha : Part x a := by
    intro σ
    by_cases h : Inside U σ
    · exact .inl ((hc σ).trans (if_pos h))
    exact .inr ((hc σ).trans (if_neg h))
  refine ⟨a,x-a,add_sub_cancel _ _,ha,ha.residual,?_,?_⟩
  · intro z hz
    refine outside.mpr ⟨_,isClosed_closure.isOpen_compl,show z ∉ closure U from
      fun h' => h h' hz,(vanishes_iff _ _).mpr ?_⟩
    intro σ hσ
    rw [hc,if_neg]
    exact fun e => hσ (vertices n 0) (subset_closure (e _))
  intro z hz h'
  refine h' ⟨U,hU,hu ⟨ha.residual.support h',hz⟩,(vanishes_iff _ _).mpr ?_⟩
  intro σ hσ
  rw [LinearMap.sub_apply,hc,if_pos hσ,sub_self]

theorem trim [NormalSpace X] (hA : IsClosed A) (hB : IsOpen B) (i : A ⊆ B)
    (x : SC X K n) : ∃ y, Part x y ∧ supp y ⊆ B ∧ ZeroOn (x-y) A := by
  have he : ZeroOn x (Bᶜ ∩ A) := fun _ h => False.elim (h.1 (i h.2))
  obtain ⟨y,z,rfl,h,_,hy,hz⟩ := split_away hB.isClosed_compl hA he
  refine ⟨y,h,fun u hu => ?_,by rw [add_sub_cancel_left]; exact hz⟩
  by_contra e
  exact hy u e hu

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
