import ConjectureE.GeometricCohomology.Restriction.SupportCohomology

/-! # Closed supports and excision -/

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

abbrev Local (A : Set X) (K : Type) [CommRing K] (n : ℕ) := Rel (sub Aᶜ) K n

theorem rel_le (hA : IsClosed A) : rCycles (Node.Cohomology.push (sub Aᶜ)) K n ≤
    closedForms A K n := fun _ h => ⟨h.1,supp_of_compl h.2 hA⟩

def localToHc (hA : IsClosed A) (K : Type) [CommRing K] (n : ℕ) :
    Local A K n →ₗ[K] Hc A K n :=
  (rBoundaries _ K n).mapQ (exactForms A K n) (Submodule.inclusion (rel_le hA))
    (by
      rintro _ ⟨y,rfl⟩
      exact ⟨⟨y.val,supp_of_compl y.property hA⟩,rfl⟩)

theorem local_surjective (hA : IsClosed A) (K : Type) [CommRing K] (n : ℕ) :
    Function.Surjective (localToHc hA K (n+1)) := by
  intro z
  obtain ⟨x,rfl⟩ := (exactForms A K _).mkQ_surjective z
  have hd : deriv x.val = 0 := x.property.1
  obtain ⟨y,hy,h⟩ := clear_closed hA x.property.2
    (by unfold Vanishes; rw [hd,map_zero])
  let u : Roc (sub Aᶜ) K (n+1) :=
    ⟨x.val - deriv y,(cocycles (chains X) K _).sub_mem x.property.1
      (Node.Cohomology.d_d y _ _),h⟩
  let v : forms A K (n+1-1) := ⟨y,hy⟩
  refine ⟨rCls u,?_⟩
  change hc (x - intoClosed A K (n+1) v) = hc x
  rw [hc,map_sub,sub_eq_self]
  exact (hc_zero _).mpr ⟨y,hy,rfl⟩

theorem local_bijective (hA : IsClosed A) (K : Type) [CommRing K] (n : ℕ) :
    Function.Bijective (localToHc hA K (n+2)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,local_surjective hA _ _⟩
  intro z hz
  obtain ⟨x,rfl⟩ := (rBoundaries (Node.Cohomology.push (sub Aᶜ)) K _).mkQ_surjective z
  obtain ⟨y,hy,hd⟩ := (hc_zero (Submodule.inclusion (rel_le hA) x)).mp hz
  change deriv y = x.val at hd
  obtain ⟨w,_,hw⟩ := clear_closed hA hy (by rw [hd]; exact x.property.2)
  apply (rCls_zero x).mpr
  refine ⟨y-deriv w,hw,?_⟩
  change deriv (y-deriv w) = x.val
  rw [deriv,map_sub,show Node.Cohomology.d _ _ _ _ (deriv w) = 0 from
    Node.Cohomology.d_d w _ _,sub_zero]
  exact hd

theorem nested (i : A ⊆ B) : Pair (sub Aᶜ) (sub Bᶜ) (𝟙 X) where
  emb := emb _
  maps x := by rw [range_sub]; exact fun h => x.property (i h)

theorem local_natural (hA : IsClosed A) (hB : IsClosed B) (i : A ⊆ B)
    (x : Local A K n) :
    extend i K n (localToHc hA K n x) = localToHc hB K n ((nested i).onRel K n x) := by
  obtain ⟨u,rfl⟩ := (rBoundaries (Node.Cohomology.push (sub Aᶜ)) K _).mkQ_surjective x
  change hc (Submodule.inclusion (closedForms_mono i) (Submodule.inclusion (rel_le hA) u)) =
    hc (Submodule.inclusion (rel_le hB) ((nested i).onCycles K n u))
  exact congrArg hc (Subtype.ext (cut_id u.val).symm)

variable {P Q : Set Y} {f : Y ⟶ X}

theorem square (hA : IsClosed A) (hf : Topology.IsOpenEmbedding f) (hr : A ⊆ Set.range f)
    (hp : ∀ y, f y ∈ A ↔ y ∈ P) : Square (sub Aᶜ) (sub Pᶜ) f where
  emb := emb _
  maps y := by rw [range_sub]; exact fun h => y.property ((hp y.val).mp h)
  left := (sub_open hA.isOpen_compl).isOpen_range
  right := hf
  sub := emb _
  inter y h := by rw [range_sub] at *; exact fun h' => h ((hp y).mpr h')
  cover x := by rw [range_sub]; exact or_iff_not_imp_left.mpr fun h => hr (not_not.mp h)

theorem square_natural (i : A ⊆ B) (j : P ⊆ Q)
    (a : Pair (sub Aᶜ) (sub Pᶜ) f) (b : Pair (sub Bᶜ) (sub Qᶜ) f) (x : Local A K n) :
    b.onRel K n ((nested i).onRel K n x) = (nested j).onRel K n (a.onRel K n x) := by
  obtain ⟨u,rfl⟩ := (rBoundaries (Node.Cohomology.push (sub Aᶜ)) K _).mkQ_surjective x
  change rCls (b.onCycles K n ((nested i).onCycles K n u)) =
    rCls ((nested j).onCycles K n (a.onCycles K n u))
  apply congrArg rCls
  apply Subtype.ext
  change cut f K n (cut (𝟙 X) K n u.val) = cut (𝟙 Y) K n (cut f K n u.val)
  rw [cut_id,cut_id]

theorem extend_bijective (i : A ⊆ B) (j : P ⊆ Q) (hA : IsClosed A) (hB : IsClosed B)
    (hf : Topology.IsOpenEmbedding f) (hr : B ⊆ Set.range f)
    (hp : ∀ y, f y ∈ A ↔ y ∈ P) (hq : ∀ y, f y ∈ B ↔ y ∈ Q)
    (h : Function.Bijective ((nested j).onRel K (n+2))) :
    Function.Bijective (extend i K (n+2)) := by
  let a := square hA hf (i.trans hr) hp
  let b := square hB hf hr hq
  have he : Function.Bijective ((nested i).onRel K (n+2)) := by
    apply (Function.Bijective.of_comp_iff' (b.excision K (n+1)) _).mp
    rw [show (b.toPair.onRel K (n+2)) ∘ (nested i).onRel K (n+2) =
      (nested j).onRel K (n+2) ∘ a.toPair.onRel K (n+2) from
        funext (square_natural i j a.toPair b.toPair)]
    exact h.comp (a.excision K (n+1))
  apply (Function.Bijective.of_comp_iff _ (local_bijective hA K n)).mp
  rw [show (extend i K (n+2)) ∘ (localToHc hA K (n+2)) =
    (localToHc hB K (n+2)) ∘ (nested i).onRel K (n+2) from
      funext (local_natural hA hB i)]
  exact (local_bijective hB K n).comp he

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
