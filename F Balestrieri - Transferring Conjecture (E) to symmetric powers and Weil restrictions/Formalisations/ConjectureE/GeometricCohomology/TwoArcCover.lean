import ConjectureE.GeometricCohomology.SuspensionDetects

/-! # The elementary one-cycle of a two-arc cover -/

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

open scoped unitInterval

def vertex (x : X) : (Sing X) _⦋0⦌ := ULift.up (constant (Domain 0) x)

theorem vertex_eq (s : (Sing X) _⦋0⦌) :
    s = vertex (morph s default) := by
  apply sub_ext
  intro t
  exact congrArg (morph s) (Subsingleton.elim _ _)

def time (s : Simplex 1) : I :=
  ⟨s.val 1,mem_Icc_of_mem_stdSimplex s.property _⟩

def edge {x y : X} (p : Path x y) : (Sing X) _⦋1⦌ :=
  ULift.up (TopCat.ofHom ⟨fun t : Domain 1 => p (time t.down),
    p.continuous.comp (((continuous_apply _).comp
      (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _)⟩)

theorem edge_face {x y : X} (p : Path x y) (i : Fin 2) :
    (Sing X).δ i (edge p) = vertex (p (time (vertices 1 (i.succAbove 0)))) := by
  apply sub_ext
  intro t
  change p (time (stdSimplex.map i.succAbove t)) = _
  rw [show t = vertices 0 0 from Subsingleton.elim _ _,vertices,stdSimplex.map_vertex]
  rfl

theorem edge_boundary {x y : X} (p : Path x y) :
    boundary (X := X) (n := 0) (simplex (Sing X) (edge p)) =
      simplex (Sing X) (vertex y) - simplex (Sing X) (vertex x) := by
  refine (simplex_boundary (Sing X) (edge p)).trans ?_
  have h₀ : time (vertices 1 ((0 : Fin 2).succAbove 0)) = 1 := by
    apply Subtype.ext
    change (Pi.single (1 : Fin 2) 1 : Fin 2 → ℝ) 1 = 1
    simp
  have h₁ : time (vertices 1 ((1 : Fin 2).succAbove 0)) = 0 := by
    apply Subtype.ext
    change (Pi.single (0 : Fin 2) 1 : Fin 2 → ℝ) 1 = 0
    simp
  rw [Fin.sum_univ_two,edge_face,edge_face,h₀,h₁,p.source,p.target]
  simp [sub_eq_add_neg]

def ends (x y : X) : Chain X 0 :=
  simplex (Sing X) (vertex y) - simplex (Sing X) (vertex x)

theorem send_ends (f : Y ⟶ X) (x y : Y) : send f (ends x y) = ends (f x) (f y) := by
  rw [send,ends,map_sub]
  exact congrArg₂ (· - ·)
    (simplex_map (TopCat.toSSet.map f) (vertex y))
    (simplex_map (TopCat.toSSet.map f) (vertex x))

theorem caps_arcs (k : B ⟶ A) (j : B ⟶ Y)
    [PathConnectedSpace A] [PathConnectedSpace Y] (x y : B) :
    ∃ c : Caps k j (ends x y), ∃ (s : (Sing A) _⦋1⦌) (t : (Sing Y) _⦋1⦌),
      c.left = simplex (Sing A) s ∧ c.right = simplex (Sing Y) t := by
  obtain ⟨p⟩ := PathConnectedSpace.joined (k x) (k y)
  obtain ⟨q⟩ := PathConnectedSpace.joined (j x) (j y)
  exact ⟨⟨simplex (Sing A) (edge p),simplex (Sing Y) (edge q),
    (edge_boundary p).trans (send_ends k x y).symm,
    (edge_boundary q).trans (send_ends j x y).symm⟩,_,_,rfl,rfl⟩

end Node.Excision

end
end ConjectureE.GeometricCohomology
