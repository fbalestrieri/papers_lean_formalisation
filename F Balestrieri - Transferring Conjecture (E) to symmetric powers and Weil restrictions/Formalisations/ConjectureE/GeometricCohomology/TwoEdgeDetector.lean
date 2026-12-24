import ConjectureE.GeometricCohomology.TwoArcCover

/-! # One integral cycle detecting first cohomology over all coefficient rings -/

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

theorem vertex_value {u : SC X K 0} (hu : deriv u = 0)
    {x y : X} (h : Joined x y) :
    u (simplex (Sing X) (vertex x)) = u (simplex (Sing X) (vertex y)) := by
  obtain ⟨p⟩ := h
  have he : u (boundary (X := X) (n := 0) (simplex (Sing X) (edge p))) = 0 :=
    DFunLike.congr_fun hu _
  rw [edge_boundary,map_sub] at he
  exact (sub_eq_zero.mp he).symm

/-- Two arcs, one on each side of the open cover, give the testing cycle. -/
theorem Square.arcs_detect (q : Square i j f) (w : k ≫ i = j ≫ f)
    [ContractibleSpace A] [ContractibleSpace Y]
    {x y : B} (h : ∀ b : B, Joined b x ∨ Joined b y) (c : Caps k j (ends x y))
    (K : Type) [CommRing K] :
    Function.Injective (evaluate K (c.suspension w)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  obtain ⟨u,rfl⟩ := (boundaries (chains X) K 1).mkQ_surjective t
  apply (cls_zero u).mpr
  apply q.one_primitive w (x := u.val) u.property
  intro v r hv hr
  let d := cut k K 0 v - cut j K 0 r
  have hd : deriv d = 0 := difference_cycle w hv hr
  have he : d (ends x y) = 0 := (c.evaluate w hv hr).symm.trans ht
  rw [ends,map_sub,sub_eq_zero] at he
  refine ⟨d (simplex (Sing B) (vertex x)),?_⟩
  intro s
  rw [vertex_eq s]
  rcases h (morph s default) with hb|hb
  · exact vertex_value hd hb
  · exact (vertex_value hd hb).trans he

def TwoEdges (z : cycles (chains X) 1) : Prop :=
  ∃ (s t : (Sing X) _⦋1⦌), z.val = simplex (Sing X) s - simplex (Sing X) t

end Node.Excision

end
end ConjectureE.GeometricCohomology
