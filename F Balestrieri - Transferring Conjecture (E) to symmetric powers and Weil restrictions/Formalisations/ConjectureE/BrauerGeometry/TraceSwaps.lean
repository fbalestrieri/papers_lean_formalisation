import ConjectureE.BrauerGeometry.TraceStabilizer
import Mathlib.Tactic.Group

/-! # A conjugation-equivariant lifting of the transpositions -/

namespace ConjectureE.BrauerGeometry.Trace

open Equiv
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 520000
set_option maxRecDepth 3500

variable {ι H : Type} [Fintype ι] [DecidableEq ι] [Group H]

/-- Multiplication data for all transpositions, including diagonal identities. -/
structure Swaps (π : H →* Perm ι) where
  u : ι → ι → H
  proj : ∀ i j, π (u i j) = swap i j
  diag : ∀ i, u i i = 1
  square : ∀ i j, u i j * u i j = 1
  symm : ∀ i j, u i j = u j i
  conj : ∀ (g : H) i j, g * u i j * g⁻¹ = u (π g i) (π g j)

variable {π : H →* Perm ι} {x y : ι} {t : H}

omit [Fintype ι] [DecidableEq ι] in
theorem conj_equal (hc : ∀ g, π g x = x → π g y = y → Commute g t)
    {g h : H} (hx : π g x = π h x) (hy : π g y = π h y) :
    g * t * g⁻¹ = h * t * h⁻¹ := by
  have he := hc (h⁻¹ * g) (by rw [map_mul,map_inv,Perm.mul_apply,hx]; exact (π h).symm_apply_apply _)
    (by rw [map_mul,map_inv,Perm.mul_apply,hy]; exact (π h).symm_apply_apply _)
  calc
    _ = h * ((h⁻¹ * g) * t) * g⁻¹ := by group
    _ = h * (t * (h⁻¹ * g)) * g⁻¹ := by rw [he.eq]
    _ = _ := by group

omit [Fintype ι] in
theorem swaps_of_stabilizer (hp : Function.Surjective π)
    (hxy : x ≠ y) (ht : π t = swap x y) (hs : t * t = 1)
    (hc : ∀ g, π g x = x → π g y = y → Commute g t) :
    Nonempty (Swaps π) := by
  have choose_pair (i j : ι) (h : i ≠ j) : ∃ g, π g x = i ∧ π g y = j := by
    obtain ⟨p,hp₀⟩ := send_pair hxy h
    obtain ⟨g,rfl⟩ := hp p
    exact ⟨g,hp₀⟩
  have pairs := choose_pair
  choose b hb hb' using pairs
  let u := fun i j => if h : i = j then (1 : H) else b i j h * t * (b i j h)⁻¹
  have hdiag (i : ι) : u i i = 1 := by simp [u]
  have hu (g : H) : u (π g x) (π g y) = g * t * g⁻¹ := by
    rw [show u (π g x) (π g y) =
      b _ _ ((π g).injective.ne hxy) * t * (b _ _ ((π g).injective.ne hxy))⁻¹ from
      dif_neg ((π g).injective.ne hxy)]
    exact conj_equal hc (hb _ _ _) (hb' _ _ _)
  refine ⟨u,?_,hdiag,?_,?_,?_⟩
  · intro i j
    by_cases h : i = j
    · rw [h,hdiag,map_one,swap_self];rfl
    obtain ⟨g,rfl,rfl⟩ := choose_pair i j h
    rw [hu,map_mul,map_mul,map_inv,ht,perm_swap]
  · intro i j
    by_cases h : i = j
    · rw [h,hdiag,mul_one]
    obtain ⟨g,rfl,rfl⟩ := choose_pair i j h
    rw [hu]
    calc
      _ = g * (t * t) * g⁻¹ := by group
      _ = _ := by rw [hs,mul_one,mul_inv_cancel]
  · intro i j
    by_cases h : i = j
    · rw [h]
    obtain ⟨g,rfl,rfl⟩ := choose_pair i j h
    have e := hu (g * t)
    rw [map_mul,ht,Perm.mul_apply,Perm.mul_apply,swap_apply_left,swap_apply_right] at e
    rw [hu,e]
    group
  · intro g i j
    by_cases h : i = j
    · rw [h,hdiag,hdiag,mul_one,mul_inv_cancel]
    obtain ⟨a,rfl,rfl⟩ := choose_pair i j h
    rw [hu,← Perm.mul_apply,← Perm.mul_apply,← map_mul,hu]
    group

end
end ConjectureE.BrauerGeometry.Trace
