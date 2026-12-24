import ConjectureE.GeometricCohomology.Restriction.SupportDescent

/-! # Compact supports and the relative groups of a closed subspace -/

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
variable {P Q R : Set X}

theorem relative_adjust {f : Y ⟶ X} (hf : Function.Injective f)
    {x : SC X K n} (hx : ZeroOn (cut f K n x) Set.univ)
    (hd : cut f K (n+1) (deriv x) = 0) :
    ∃ y : SC X K n, cut f K n y = 0 ∧ deriv y = deriv x := by
  obtain ⟨z,_,he⟩ := germs_primitive hx ((cut_deriv _ _).symm.trans hd)
  obtain ⟨w,hw⟩ := extend_singular hf K (n-1) z
  change cut f K (n-1) w = z at hw
  refine ⟨x - Node.Cohomology.d (chains X) K (n-1) n w,?_,?_⟩
  · rw [map_sub,cut_d,hw,he,sub_self]
  rw [deriv_sub,show deriv (Node.Cohomology.d _ _ _ _ w) = 0 from
    Node.Cohomology.d_d _ _ _,sub_zero]

theorem relative_vanish_of_exact
    (h : Subsingleton (Hc Pᶜ K (n+1))) (x : Roc (Support.sub P) K (n+1))
    (he : ExactOn x.val P P) : rCls x = 0 := by
  obtain ⟨y,hy,ey⟩ := ExactOn.succ.mp he
  let u : closedForms Pᶜ K (n+1) := ⟨x.val-deriv y,(cocycles _ _ _).sub_mem
    x.property.1 (Node.Cohomology.d_d _ _ _),fun _ h e => ey _ e h⟩
  obtain ⟨z,hz,ez⟩ := (hc_zero u).mp (Subsingleton.elim _ _)
  have he : deriv (z+y) = x.val :=
    (map_add _ _ _).trans ((congrArg (· + deriv y) ez).trans (sub_add_cancel _ _))
  have hr : RelativeOn z P P :=
    (show ZeroOn z P from fun _ e h => hz h e).relative _
  have hx : ZeroOn (cut (Support.sub P) K n (z+y)) Set.univ := by
    exact ZeroOn.mono (hr.add hy) (fun u _ => u.property)
  obtain ⟨w,hw,hw'⟩ := relative_adjust (emb P).injective hx
    (by rw [he]; exact x.property.2)
  exact (rCls_zero x).mpr ⟨w,hw,hw'.trans he⟩

theorem relative_vanish [CompactSpace X] [T2Space X] (hp : IsClosed P)
    (hl : Weak.Local (fun _ => P) 0 K (n+1) P) (h : Subsingleton (Hc Pᶜ K (n+1))) :
    Subsingleton (Node.Excision.Rel (Support.sub P) K (n+1)) := by
  obtain ⟨U,_,_,i,hs,he⟩ := hl.compact hp.isCompact isOpen_univ (Set.subset_univ _)
  have hz (u : Node.Excision.Rel (Support.sub P) K (n+1)) : u = 0 := by
    obtain ⟨x,rfl⟩ := (rBoundaries _ _ _).mkQ_surjective u
    exact relative_vanish_of_exact h x ((he 0 le_rfl hs x.val (ZeroOn.of_eq x.property.1)
      (RelativeOn.of_eq x.property.2)).mono i)
  exact ⟨fun u v => (hz u).trans (hz v).symm⟩

theorem restrict_injective {f : Y ⟶ X} (hf : Function.Injective f)
    (h : Subsingleton (Node.Excision.Rel f K n)) : Function.Injective (restrict f K n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨z,rfl⟩ := (exact_restriction (n := n) (extend_singular hf K (n-1)) u).mp hu
  rw [Subsingleton.elim z 0,map_zero]

theorem restrict_surjective {f : Y ⟶ X} (hf : Function.Injective f)
    (h : Subsingleton (Node.Excision.Rel f K (n+1))) : Function.Surjective (restrict f K n) := by
  intro u
  obtain ⟨x,rfl⟩ := (boundaries _ _ _).mkQ_surjective u
  obtain ⟨y,hy⟩ := extend_singular hf K n x.val
  change cut f K n y = x.val at hy
  have hd : cut f K (n+1) (deriv y) = 0 := by rw [cut_deriv,hy]; exact x.property
  let v : Roc f K (n+1) := ⟨deriv y,Node.Cohomology.d_d _ _ _,hd⟩
  obtain ⟨w,hw,e⟩ := (rCls_zero v).mp (Subsingleton.elim _ _)
  change SC X K n at w
  change cut f K n w = 0 at hw
  change deriv w = deriv y at e
  let z : cocycles (chains X) K n := ⟨y-w,show deriv _ = 0 by rw [deriv_sub,e,sub_self]⟩
  refine ⟨cls z,?_⟩
  change cls (cycleMap (Node.Cohomology.push f) (RingHom.id _) n z) = cls x
  apply congrArg cls
  apply Subtype.ext
  change cut f K n (y-w) = x.val
  rw [map_sub,hy,hw,sub_zero]

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
