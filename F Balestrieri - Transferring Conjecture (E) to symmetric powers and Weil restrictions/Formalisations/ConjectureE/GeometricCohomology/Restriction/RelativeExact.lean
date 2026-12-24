import ConjectureE.GeometricCohomology.Restriction.UniformRelative

/-! # From relative cohomology to relative germ primitives -/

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

theorem ZeroOn.of_eq {x : SC X K n} (h : x = 0) : ZeroOn x A :=
  h.symm ▸ ZeroOn.zero

theorem ZeroOn.univ {x : SC X K n} : ZeroOn x Set.univ ↔ supp x ⊆ ∅ := by
  constructor
  · exact fun h z hz => False.elim (h z trivial hz)
  exact fun h _ _ e => h e

theorem RelativeOn.of_eq {x : SC X K n} (h : cut (Support.sub P) K n x = 0) :
    RelativeOn x A P := ZeroOn.of_eq h

theorem germs_primitive {x : SC X K n} (hx : ZeroOn x Set.univ) (hd : deriv x = 0) :
    ∃ y : SC X K (n-1), ZeroOn y Set.univ ∧ Node.Cohomology.d (chains X) K (n-1) n y = x := by
  cases n with
  | zero =>
    have he : x = 0 := by
      refine simplex_ext (P := Sing X) ?_
      intro σ
      obtain ⟨U,_,hu,h⟩ := outside.mp (hx (morph σ default) trivial)
      exact (vanishes_iff _ _).mp h σ (fun t =>
        (Subsingleton.elim (default : Domain 0) (ULift.up t)) ▸ hu)
    exact ⟨0,ZeroOn.zero,(map_zero _).trans he.symm⟩
  | succ n =>
    obtain ⟨y,hy,he⟩ := clear_closed isClosed_empty (ZeroOn.univ.mp hx)
      (by unfold Support.Vanishes; rw [hd,map_zero])
    refine ⟨y,ZeroOn.univ.mpr hy,?_⟩
    symm
    apply sub_eq_zero.mp
    refine simplex_ext (P := Sing X) ?_
    exact fun σ => (vanishes_iff _ _).mp he σ (fun _ => fun h => h)

theorem germ_cocycle {x : SC X K n} (h : ZeroOn (deriv x) Set.univ) :
    ∃ y : SC X K n, deriv y = 0 ∧ ZeroOn (x-y) Set.univ := by
  obtain ⟨z,hz,he⟩ := germs_primitive h (Node.Cohomology.d_d _ _ _)
  change SC X K n at z
  change deriv z = deriv x at he
  exact ⟨x-z,by rw [deriv_sub,he,sub_self],by rw [sub_sub_cancel]; exact hz⟩

theorem relative_exact (h : Subsingleton (Node.Excision.Rel (Support.sub P) K n))
    {x : SC X K n} (hd : ZeroOn (deriv x) Set.univ) (hp : RelativeOn x Set.univ P) :
    ExactOn x Set.univ P := by
  obtain ⟨y,hy,e⟩ := germ_cocycle hd
  have ht := hp.replace e
  have he : deriv (cut (Support.sub P) K n y) = 0 := cut_closed _ hy
  obtain ⟨z,hz,hz'⟩ := germs_primitive (x := cut (Support.sub P) K n y) ht he
  obtain ⟨w,hw⟩ := extend_singular (emb P).injective K (n-1) z
  change cut (Support.sub P) K (n-1) w = z at hw
  have hr : RelativeOn w Set.univ P := by unfold RelativeOn; rw [hw]; exact hz
  let v := Node.Cohomology.d (chains X) K (n-1) n w
  have hv : cut (Support.sub P) K n (y-v) = 0 := by
    unfold v
    rw [map_sub,cut_d,hw,hz',sub_self]
  let u : Roc (Support.sub P) K n :=
    ⟨y-v,(cocycles (chains X) K n).sub_mem hy (Node.Cohomology.d_d _ _ _),hv⟩
  obtain ⟨b,hb,hb'⟩ := (rCls_zero u).mp (Subsingleton.elim _ _)
  have he' : Node.Cohomology.d (chains X) K (n-1) n (b+w) = y :=
    (map_add _ _ _).trans ((congrArg (· + v) hb').trans (sub_add_cancel _ _))
  exact ⟨b+w,(RelativeOn.of_eq hb).add hr,by rw [he']; exact e⟩

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
