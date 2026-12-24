import ConjectureE.PrimeDensity.MeanLaws

/-! # Isolating Frobenius elements generating a prescribed cyclic subgroup -/

open NumberField Ideal Filter Topology
namespace ConjectureE.PrimeDensity
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

open Classical

variable {G : Type} [Group G]

def inside (H : Subgroup G) (x : G) : ℝ := if x ∈ H then 1 else 0
def generates (H : Subgroup G) (x : G) : ℝ := if Subgroup.zpowers x = H then 1 else 0

variable [Fintype G] (φ : Nat.Primes → (G → ℝ) →+ ℝ)

theorem inside_sum (H : Subgroup G) : ∑ x, inside H x = (Nat.card H : ℝ) := by
  simp only [inside,Finset.sum_boole]
  letI : Fintype {x // x ∈ H} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact congrArg Nat.cast (Fintype.card_subtype (fun x => x ∈ H)).symm

theorem generator_formula (H : Subgroup G) :
    generates H = inside H - ∑ B : Subgroup G with B < H, generates B := by
  funext x
  simp only [Pi.sub_apply,Finset.sum_apply,inside,generates,
    Finset.sum_ite_eq,Finset.mem_filter,Finset.mem_univ,true_and,← Subgroup.zpowers_le]
  by_cases he : Subgroup.zpowers x = H
  · simp [he]
  simp [lt_iff_le_and_ne,he]

/-- Recover the average for generators by subtracting the contributions
from proper subgroups. This does not distinguish different generators. -/
theorem generator_mean (h : ∀ H : Subgroup G,
    Mean (fun p => φ p (inside H)) (Nat.card H)) (H : Subgroup G) :
    Mean (fun p => φ p (generates H)) (∑ x, generates H x) := by
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    let T := Finset.univ.filter fun B : Subgroup G => B < H
    have hs := Mean.sum T (fun B p => φ p (generates B)) (fun B => ∑ x, generates B x)
      (fun B hB => ih B (Finset.mem_filter.mp hB).2)
    rw [generator_formula H]
    simp only [map_sub,map_sum,Pi.sub_apply,Finset.sum_apply,Finset.sum_sub_distrib,inside_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := T)]
    exact (h H).sub hs

theorem frequent_generators (h : ∀ H : Subgroup G,
    Mean (fun p => φ p (inside H)) (Nat.card H)) (g : G) :
    ∃ᶠ p in cofinite, φ p (generates (Subgroup.zpowers g)) ≠ 0 := by
  apply (generator_mean φ h _).frequent
  refine (Finset.sum_pos' ?_ ⟨g,Finset.mem_univ _,?_⟩).ne'
  · intro i _
    unfold generates
    split <;> norm_num
  · simp [generates]

end
end ConjectureE.PrimeDensity
