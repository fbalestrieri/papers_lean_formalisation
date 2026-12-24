import ConjectureE.GeometricCohomology.Restriction.ClosedSupports

/-! # Connecting maps for pairs with contractible ambient space -/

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

variable {i : Y ⟶ X}

def liftSC (hi : Function.Injective i) (K : Type) [Field K] (n : ℕ) :
    SC Y K n →ₗ[K] SC X K n :=
  ((cut i K n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (extend_singular hi K n))).choose

theorem cut_lift (hi : Function.Injective i) (x : SC Y K n) :
    cut i K n (liftSC hi K n x) = x :=
  DFunLike.congr_fun ((cut i K n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (extend_singular hi K n))).choose_spec x

def dLift (hi : Function.Injective i) (K : Type) [Field K] (n : ℕ) :
    cocycles (chains Y) K n →ₗ[K] Roc i K (n+1) :=
  (((Node.Cohomology.d (chains X) K n (n+1)).comp (liftSC hi K n)).domRestrict _).codRestrict _
    (by
      intro x
      refine ⟨Node.Cohomology.d_d _ _ _,?_⟩
      change cut i K (n+1) (deriv (liftSC hi K n x.val)) = 0
      rw [cut_deriv,cut_lift]
      exact x.property)

theorem dLift_mem (hi : Function.Injective i) (x : cocycles (chains Y) K (n+1))
    (hx : x ∈ boundaries (chains Y) K (n+1)) :
    dLift hi K (n+1) x ∈ rBoundaries (Node.Cohomology.push i) K (n+2) := by
  obtain ⟨y,rfl⟩ := hx
  let v : SC X K (n+1) := liftSC hi K (n+1) (deriv y) - deriv (liftSC hi K n y)
  have he : cut i K (n+1) v = 0 := by
    unfold v
    rw [map_sub,cut_lift,cut_deriv,cut_lift,sub_self]
  refine ⟨⟨v,he⟩,Subtype.ext ?_⟩
  change deriv v = deriv (liftSC hi K (n+1) (deriv y))
  unfold v
  rw [deriv,map_sub,show Node.Cohomology.d _ _ _ _ (deriv (liftSC hi K n y)) = 0 from
    Node.Cohomology.d_d _ _ _,sub_zero]

def connect (hi : Function.Injective i) (K : Type) [Field K] (n : ℕ) :
    Singular Y K (n+1) →ₗ[K] Node.Excision.Rel i K (n+2) :=
  (boundaries _ _ _).mapQ (rBoundaries _ _ _) (dLift hi K (n+1))
    (fun x hx => dLift_mem hi x hx)

theorem connect_cls (hi : Function.Injective i) (x : cocycles (chains Y) K (n+1)) :
    connect hi K n (cls x) = rCls (dLift hi K (n+1) x) := rfl

theorem connect_rep (hi : Function.Injective i) (x : cocycles (chains Y) K (n+1))
    (y : Roc i K (n+2)) (v : SC X K (n+1))
    (hx : cut i K (n+1) v = x.val) (hy : deriv v = y.val) :
    connect hi K n (cls x) = rCls y := by
  rw [connect_cls,← sub_eq_zero,rCls,rCls,← map_sub]
  apply (rCls_zero _).mpr
  refine ⟨liftSC hi K (n+1) x.val - v,?_,?_⟩
  · change cut i K (n+1) (_ - _) = 0
    rw [map_sub,cut_lift,hx,sub_self]
  change deriv (liftSC hi K (n+1) x.val - v) = deriv (liftSC hi K (n+1) x.val) - y.val
  rw [deriv_sub,hy]

theorem connect_bijective [ContractibleSpace X] (hi : Function.Injective i)
    (K : Type) [Field K] (n : ℕ) : Function.Bijective (connect hi K n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := (boundaries _ _ _).mkQ_surjective z
    obtain ⟨v,hv,hd⟩ := (rCls_zero (dLift hi K (n+1) x)).mp hz
    change SC X K (n+1) at v
    change cut i K (n+1) v = 0 at hv
    change deriv (n := n+1) v = deriv (liftSC hi K (n+1) x.val) at hd
    let u : cocycles (chains X) K (n+1) := ⟨liftSC hi K (n+1) x.val - v,
      show deriv _ = 0 from by rw [deriv_sub,hd,sub_self]⟩
    have hu : cycleMap (Node.Cohomology.push i) (RingHom.id _) (n+1) u = x := by
      apply Subtype.ext
      change cut i K (n+1) (liftSC hi K (n+1) x.val - v) = x.val
      rw [map_sub,cut_lift,hv,sub_zero]
    haveI := contractible_zero X K n
    change cls x = 0
    rw [← hu]
    exact (congrArg (restrict i K (n+1)) (Subsingleton.elim (cls u) 0)).trans (map_zero _)
  · intro z
    obtain ⟨y,rfl⟩ := (rBoundaries _ _ _).mkQ_surjective z
    let w : cocycles (chains X) K (n+2) := ⟨y.val,y.property.1⟩
    haveI := contractible_zero X K (n+1)
    obtain ⟨v,hd⟩ := (cls_zero w).mp (Subsingleton.elim _ _)
    change deriv (n := n+1) v = y.val at hd
    let x : cocycles (chains Y) K (n+1) := ⟨cut i K (n+1) v,show deriv _ = 0 from by
      rw [← cut_deriv,hd]; exact y.property.2⟩
    exact ⟨cls x,connect_rep hi x y v rfl hd⟩

theorem connect_natural (i : A ⊆ B) (x : Singular (space Aᶜ) K (n+1)) :
    (nested i).onRel K (n+2) (connect (emb Aᶜ).injective K n x) =
      connect (emb Bᶜ).injective K n (restrict (incl (Set.compl_subset_compl.mpr i)) K _ x) := by
  obtain ⟨u,rfl⟩ := (boundaries _ _ _).mkQ_surjective x
  let v := liftSC (emb Aᶜ).injective K (n+1) u.val
  let j := incl (Set.compl_subset_compl.mpr i)
  symm
  refine connect_rep _ (cycleMap (Node.Cohomology.push j) (RingHom.id _) _ u)
    ((nested i).onCycles K _ (dLift (emb Aᶜ).injective K _ u)) v ?_ ?_
  · change cut (sub Bᶜ) K (n+1) v = cut j K (n+1) u.val
    unfold j v
    rw [← cut_sub (Set.compl_subset_compl.mpr i),cut_lift]
  exact (cut_id (deriv v)).symm

theorem nested_bijective [ContractibleSpace X] (i : A ⊆ B)
    (h : Function.Bijective (restrict (incl (Set.compl_subset_compl.mpr i)) K (n+1))) :
    Function.Bijective ((nested i).onRel K (n+2)) := by
  apply (Function.Bijective.of_comp_iff _ (connect_bijective (emb Aᶜ).injective K n)).mp
  rw [show (nested i).onRel K (n+2) ∘ connect (emb Aᶜ).injective K n =
      connect (emb Bᶜ).injective K n ∘ restrict (incl (Set.compl_subset_compl.mpr i)) K (n+1)
    from funext (connect_natural i)]
  exact (connect_bijective (emb Bᶜ).injective K n).comp h

/-- The suspension isomorphism for two open contractible sets. -/
def suspension (q : Cover S U V W) [ContractibleSpace U] [ContractibleSpace V]
    (K : Type) [Field K] (n : ℕ) :
    Singular (space W) K (n+1) ≃ₗ[K] Singular (space S) K (n+2) :=
  (LinearEquiv.ofBijective _ (connect_bijective (incl_emb q.j).injective K n)).trans
    ((LinearEquiv.ofBijective _ (q.square.excision K (n+1))).symm.trans
      (LinearEquiv.ofBijective _ (forget_contractible (incl_emb q.i).injective K (n+1))))

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
