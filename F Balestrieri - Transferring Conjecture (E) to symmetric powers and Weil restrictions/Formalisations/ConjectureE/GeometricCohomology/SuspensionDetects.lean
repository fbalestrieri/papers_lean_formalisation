import ConjectureE.GeometricCohomology.SuspendCycle

/-! # Detection of cohomology by suspended cycles -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Excision

open CategoryTheory AlgebraicTopology

open scoped Simplicial
open Cohomology Subdivision
variable {K : Type} [CommRing K] {n : ℕ}
    {X Y Z A B C : TopCat.{0}}
    {i : A ⟶ X} {j : B ⟶ Y} {f : Y ⟶ X}

variable {k : B ⟶ A}

namespace Square

variable (q : Square i j f) (w : k ≫ i = j ≫ f)
    [ContractibleSpace A] [ContractibleSpace Y]
include q w

/-- Injectivity of evaluation passes from the equator to its suspension. -/
theorem suspension_detects (hk : Function.Injective k)
    {z : cycles (chains B) (n+1)} (c : Caps k j z.val)
    (hz : Function.Injective (evaluate K z)) :
    Function.Injective (evaluate K (c.suspension w)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  obtain ⟨x,rfl⟩ := (boundaries (chains X) K (n+2)).mkQ_surjective t
  have hx : deriv x.val = 0 := x.property
  obtain ⟨u,hu⟩ := local_primitive i hx
  obtain ⟨v,hv⟩ := local_primitive f hx
  let r : cocycles (chains B) K (n+1) :=
    ⟨_,difference_cycle w hu hv⟩
  have hr : cls r = 0 := by
    apply hz
    rw [map_zero]
    exact (c.evaluate w hu hv).symm.trans ht
  have he := (cls_zero r).mp hr
  rw [Nat.add_sub_cancel] at he
  obtain ⟨b,hb⟩ := he
  exact (cls_zero x).mpr (q.correct w hk hx hu hv b hb)

/-- Degree one uses constants in place of lower-dimensional primitives. -/
theorem one_primitive {x : SC X K 1} (hx : deriv x = 0)
    (h : ∀ (u : SC A K 0) (v : SC Y K 0),
      deriv u = cut i K _ x → deriv v = cut f K _ x →
      ∃ a : K, ∀ σ, (cut k K 0 u - cut j K 0 v) (simplex (Sing B) σ) = a) :
    ∃ y : SC X K 0, deriv y = x := by
  obtain ⟨u,hu⟩ := local_primitive i hx
  obtain ⟨v,hv⟩ := local_primitive f hx
  obtain ⟨a,ha⟩ := h u v hu hv
  let c : cocycles (chains A) K 0 := constZero (Sing A) a
  refine q.global_primitive w hx (u := u - c.val) ?_ hv ?_
  · rw [deriv_sub,hu,show deriv c.val = 0 from c.property,sub_zero]
  · rw [map_sub,sub_eq_iff_eq_add',← sub_eq_iff_eq_add]
    apply simplex_ext (P := Sing B)
    intro σ
    exact (ha σ).trans ((cut_apply k c.val σ).trans
      (assign_simplex (Sing A) (fun _ => a) _)).symm

theorem one_zero [PathConnectedSpace B] (K : Type) [CommRing K] :
    Subsingleton (Singular X K 1) := by
  have hz (t : Singular X K 1) : t = 0 := by
    obtain ⟨x,rfl⟩ := (boundaries (chains X) K 1).mkQ_surjective t
    apply (cls_zero x).mpr
    apply q.one_primitive w (x := x.val) x.property
    intro u v hu hv
    let r : cocycles (chains B) K 0 := ⟨_,difference_cycle w hu hv⟩
    let b : (Sing B) _⦋0⦌ := ULift.up (constant (Domain 0) (Classical.arbitrary B))
    exact ⟨_,fun σ => zero_constant r σ b⟩
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Square

end Node.Excision

end
end ConjectureE.GeometricCohomology
