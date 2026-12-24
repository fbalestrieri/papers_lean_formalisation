import ConjectureE.GeometricCohomology.FrameDifference

/-! # The orders of a trivialised line bundle along a finite boundary -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Picard
open Infinitesimal SheafLift SheafLift.Purity TopologicalSpace ChowFiniteOrder Divisor
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 890000
set_option maxRecDepth 3500

variable {X Y S T V U : Scheme.{0}} {k K F L σ : Type} [Field k] [Field K] [Field F] [Field L]

open Pic.Frame

variable [IsIntegral Y]
abbrev Boundary (j : X ⟶ Y) := {t : Y // CodimOne t ∧ t ∉ Set.range j}

theorem finite_boundary [NoetherianSpace Y] (j : X ⟶ Y) [IsOpenImmersion j] [Nonempty X] :
    Finite (Boundary j) := by
  obtain ⟨S,hS,hc,hi,e⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible j.isOpenMap.isOpen_range.isClosed_compl
  haveI := hS.to_subtype
  let g : S → Y := fun s => (hi s.val s.property).genericPoint
  suffices Set.Finite {t : Y | CodimOne t ∧ t ∉ Set.range j} from this.to_subtype
  apply (Set.finite_range g).subset
  rintro t ⟨ht,hn⟩
  obtain ⟨s,hs,hs'⟩ := Set.mem_sUnion.mp (e ▸ (show t ∈ (Set.range j)ᶜ from hn) : t ∈ ⋃₀ S)
  let a : S := ⟨s,hs⟩
  have hg : IsGenericPoint (g a) s := (hi s hs).isGenericPoint_genericPoint (hc s hs)
  have he : g a ≠ genericPoint Y := by
    intro he
    have hu : g a ∈ (Set.range j)ᶜ := by
      rw [e]
      exact Set.mem_sUnion.mpr ⟨s,hs,hg.mem⟩
    rw [he] at hu
    obtain ⟨u⟩ := ‹Nonempty X›
    exact hu (((genericPoint_spec Y).specializes (Set.mem_univ (j u))).mem_open
      j.isOpenMap.isOpen_range (Set.mem_range_self u))
  exact ⟨a,(ht.2 _ (hg.specializes hs')).resolve_left he⟩

variable (j : X ⟶ Y) (π : Boundary j → Y.functionFieldˣ)

/-- The choice of frame over the open is shared by every boundary
divisor. The coordinates refer to this one trivialisation. -/
def Orders (x : Pic.H Y) (d : Boundary j → ℤ) : Prop :=
  ∃ (z : Pic.Rep Y) (A : Pic.Frame z) (hA : At (genericMorphism Y) A),
    Pic.cls z = x ∧ Set.range j ⊆ A.domain ∧
    ∀ t : Boundary j, ∃ (B : Pic.Frame z) (hB : At (genericMorphism Y) B),
      t.val ∈ B.domain ∧ ratio hB hA / (π t) ^ (d t) ∈ Regular t.val

variable {j π} {x y : Pic.H Y} {a b : Boundary j → ℤ}

theorem Orders.sub (h : Orders j π x a) (g : Orders j π y b) :
    Orders j π (x - y) (a - b) := by
  obtain ⟨z,A,hA,rfl,ha,h₁⟩ := h
  obtain ⟨w,C,hC,rfl,hc,h₂⟩ := g
  refine ⟨z-w,diff A C,Pic.through_meet hA hC,map_sub (Pic.classMap Y) _ _,
    fun _ e => diff_mem (ha e) (hc e),?_⟩
  intro t
  obtain ⟨B,hB,hb,hr⟩ := h₁ t
  obtain ⟨E,hE,he,hs⟩ := h₂ t
  refine ⟨diff B E,Pic.through_meet hB hE,diff_mem hb he,?_⟩
  rw [Pi.sub_apply,diff_ratio hB hA hE hC,zpow_sub,← div_eq_mul_inv,div_div_div_comm]
  exact (Regular t.val).div_mem hr hs

theorem Orders.vanish [∀ t : Y, UniqueFactorizationMonoid (Y.presheaf.stalk t)]
    (h : Orders j π x 0) : x = 0 := by
  obtain ⟨z,A,ha,rfl,hA,H⟩ := h
  choose P hp using near z
  let r (i : Y) := ratio (through_of_mem (hp i)) ha
  apply (Pic.cls_zero z).mpr
  refine trivial_of_equations (X := Y) (Y := Y) (Category.comp_id (genericMorphism Y)) P hp r
    (fun _ _ => (ratio_div _ _ _).symm) ?_
  intro i s _ hs
  change r i ∈ Regular (X := Y) s
  apply regular_detect (X := Y)
  intro p h
  have hi := (prime_spec h).mem_open (P i).test.hom.isOpenMap.isOpen_range hs
  by_cases e : primePoint h ∈ Set.range j
  · exact ratio_regular (Category.comp_id (genericMorphism Y)) _ ha hi (hA e)
  obtain ⟨B,hb,hB,hr⟩ := H ⟨_,prime_codim h,e⟩
  rw [Pi.zero_apply,zpow_zero,div_one] at hr
  unfold r
  rw [← ratio_mul _ hb ha]
  exact (Regular _).mul_mem
    (ratio_regular (Category.comp_id (genericMorphism Y)) _ hb hi hB) hr

theorem orders_exist [IsOpenImmersion j] [Nonempty X]
    (hπ : ∀ t : Boundary j, ∀ b : Y.functionFieldˣ, ∃ d : ℤ, b / π t ^ d ∈ Regular t.val)
    (hx : cohomologicalPullback j 1 x = 0) : ∃ d, Orders j π x d := by
  obtain ⟨z,rfl⟩ := Pic.onto x
  obtain ⟨u,hu⟩ := Pic.trivial_of_zero (U := Test j) (z := z) hx
  let A : Pic.Frame z := ⟨Test j,inferInstance,u,hu⟩
  have ha : At (genericMorphism Y) A :=
    through_of_mem (show j (Classical.arbitrary X) ∈ A.domain from Set.mem_range_self _)
  choose P hP using near z
  choose d hd using fun t : Boundary j => hπ t (ratio (through_of_mem (hP t.val)) ha)
  exact ⟨d,z,A,ha,rfl,Set.Subset.rfl,fun t => ⟨P t.val,through_of_mem (hP t.val),hP _,hd t⟩⟩

end
end ConjectureE.BrauerGeometry.Picard
