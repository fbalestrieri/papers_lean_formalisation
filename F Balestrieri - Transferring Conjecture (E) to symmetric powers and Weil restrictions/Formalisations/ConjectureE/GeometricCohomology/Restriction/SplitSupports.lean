import ConjectureE.GeometricCohomology.Restriction.ChartSupports

/-! # Splitting closed forms over two open sets -/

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

variable [CompactSpace X] [T2Space X]

theorem split_closed (hA : IsOpen A) (hB : IsOpen B)
    (h : Subsingleton (Hc (A ∩ B) K (n+1))) {x : SC X K n} (hx : supp x ⊆ A ∪ B)
    (hd : deriv x = 0) : ∃ a b : SC X K n, supp a ⊆ A ∧ supp b ⊆ B ∧
      deriv a = 0 ∧ deriv b = 0 ∧ a + b = x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := split hA hB hx
  have he : deriv a + deriv b = 0 := (map_add _ _ _).symm.trans hd
  have hda : supp (deriv a) ⊆ A ∩ B := by
    refine Set.subset_inter ((supp_deriv a).trans ha) ?_
    rw [eq_neg_of_add_eq_zero_left he,← neg_one_smul K]
    exact (supp_smul _ _).trans ((supp_deriv b).trans hb)
  let c : closedForms (A ∩ B) K (n+1) :=
    ⟨deriv a,Node.Cohomology.d_d a _ _,hda⟩
  obtain ⟨v,hv,hv'⟩ := (hc_zero c).mp (Subsingleton.elim _ _)
  change deriv v = deriv a at hv'
  refine ⟨a-v,v+b,(supp_sub _ _).trans
    (Set.union_subset ha (hv.trans Set.inter_subset_left)),
    (supp_add _ _).trans (Set.union_subset (hv.trans Set.inter_subset_right) hb),
    ?_,?_,by rw [← add_assoc,sub_add_cancel]⟩
  · rw [deriv_sub,hv',sub_self]
  exact (map_add _ _ _).trans ((congrArg (· + deriv b) hv').trans he)

def High (A : Set X) (K : Type) [Field K] : Prop := ∀ n : ℕ, Subsingleton (Hc A K (n+5))

omit [CompactSpace X] [T2Space X] in
theorem empty (X : TopCat.{0}) (K : Type) [Field K] (n : ℕ) :
    Subsingleton (Hc (∅ : Set X) K (n+1)) := by
  have h (z : Hc (∅ : Set X) K (n+1)) : z = 0 := by
    obtain ⟨x,rfl⟩ := (exactForms _ _ _).mkQ_surjective z
    have hd : deriv x.val = 0 := x.property.1
    obtain ⟨y,hy,e⟩ := clear_closed isClosed_empty x.property.2
      (by unfold Vanishes; rw [hd,map_zero])
    apply (hc_zero x).mpr
    refine ⟨y,hy,?_⟩
    symm
    apply sub_eq_zero.mp
    refine simplex_ext (P := Sing X) ?_
    exact fun σ => (vanishes_iff _ _).mp e σ (fun _ => fun h => h)
  exact ⟨fun a b => (h a).trans (h b).symm⟩

omit [CompactSpace X] [T2Space X] in
theorem High.empty (X : TopCat.{0}) (K : Type) [Field K] : High (∅ : Set X) K :=
  fun n => Support.empty X K (n+4)

theorem High.union (hA : IsOpen A) (hB : IsOpen B)
    (a : High A K) (b : High B K) (h : High (A ∩ B) K) : High (A ∪ B) K := by
  intro n
  have ha := a n
  have hb := b n
  have he (z : Hc (A ∪ B) K (n+5)) : z = 0 := by
    obtain ⟨x,rfl⟩ := (exactForms _ _ _).mkQ_surjective z
    obtain ⟨u,v,hu,hv,du,dv,e⟩ := split_closed hA hB (h (n+1)) x.property.2 x.property.1
    obtain ⟨w,hw,dw⟩ := (hc_zero (n := n+4) (K := K) (A := A) ⟨u,du,hu⟩).mp
      (Subsingleton.elim _ _)
    obtain ⟨t,ht,dt⟩ := (hc_zero (n := n+4) (K := K) (A := B) ⟨v,dv,hv⟩).mp
      (Subsingleton.elim _ _)
    exact (hc_zero x).mpr ⟨w+t,(supp_add _ _).trans (Set.union_subset_union hw ht),
      (map_add _ _ _).trans ((congrArg₂ (· + ·) dw dt).trans e)⟩
  exact ⟨fun x y => (he x).trans (he y).symm⟩

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
