import ConjectureE.Implicit.GrowthEstimate

/-! # Cancellation at every pole of the plane coordinate -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
open Deformation
namespace Growth
variable {R S K : Type} [CommRing R] [CommRing S] [Algebra R[X] S] (b : PowerBasis R[X] S)
    [Field K] (V : ValuationSubring K) (φ : S →+* K)
    (hc : ∀ a : R, φ (scalar S a) ∈ V)

def Regular (z : K) := ∃ v : V, IsUnit v ∧ (v : K) = z

theorem Regular.nonzero {V : ValuationSubring K} {z : K} (h : Regular V z) : z ≠ 0 := by
  obtain ⟨v,hv,rfl⟩ := h
  exact (hv.map V.subtype).ne_zero

theorem Regular.div {V : ValuationSubring K} {z w : K} (h : Regular V z) (g : Regular V w) :
    Regular V (z/w) := by
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨_,⟨u,rfl⟩,rfl⟩ := g
  refine ⟨v * (↑(u⁻¹) : V),hv.mul (u⁻¹).isUnit,?_⟩
  change V.subtype (v * _) = V.subtype v / V.subtype u
  rw [map_mul,map_units_inv,div_eq_mul_inv]

theorem pole_unit {t y : K} (ht : t ∉ V) (hy : y ∈ V) :
    Regular V (1 + y * t⁻¹) := by
  let a : V := ⟨t⁻¹,(V.mem_or_inv_mem t).resolve_left ht⟩
  have ha : ¬IsUnit a := by
    rintro ⟨u,hu⟩
    have e : V.subtype u = t⁻¹ := congrArg Subtype.val hu
    have he : V.subtype (↑(u⁻¹) : V) = t := by rw [map_units_inv,e,inv_inv]
    exact ht (he ▸ (↑(u⁻¹) : V).property)
  let b : V := ⟨y,hy⟩
  refine ⟨1+b*a,?_,rfl⟩
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one (a := 1+b*a) (b := (-b)*a) (by ring)).resolve_right
    fun h => ha (isUnit_of_mul_isUnit_right h)

include hc in
theorem capped {n : ℕ} {u : K} (t : R) (ht : φ (x R S) ∉ V)
    (hu : u * (φ (x R S))⁻¹^n ∈ V) :
    Regular V ((φ (line t S * x R S^n) + u) * (φ (x R S))⁻¹^(n+1)) := by
  have hn : φ (x R S) ≠ 0 := fun h => ht (h ▸ V.zero_mem)
  have he := V.sub_mem hu (hc t)
  convert pole_unit V ht he using 1
  rw [line,map_mul,map_sub,map_pow,pow_succ ((φ (x R S))⁻¹),inv_pow]
  field_simp
  ring

variable (t : R) (m N D : ℕ) (f : MvPolynomial (Vars b m N D) S →+* K)

include hc in
/-- At every valuation containing the ground field where T has a pole,
the rational function H / ((T − t) T^(nN)) is a unit. -/
theorem cancels [Nontrivial S] {k : ℕ} (hk : k ≤ N) (cost : Cost b k)
    (ht : φ (x R S) ∉ V) (he : f.comp C = φ) (hv : ∀ i, f (X i) ∈ V) :
    Regular V (f (H b t m N D) / φ (source t (S := S) m N)) := by
  let s := (φ (x R S))⁻¹
  have hn : φ (x R S) ≠ 0 := fun h => ht (h ▸ V.zero_mem)
  have hs : s ∈ V := (V.mem_or_inv_mem _).resolve_left ht
  have hs' : φ (x R S) * s ∈ V := by rw [show s = _ from rfl,mul_inv_cancel₀ hn]; exact V.one_mem
  let δ : MvPolynomial (Vars b m N D) S := block b 0 (m*N+1)
  have hb : Slim b (m*N) δ := block_bound b le_rfl
  have hu : f δ * s^(N*(m+1)) ∈ V := by
    have H := scaled_slim b V φ hc f hs hs' he hv cost hb
    have e : N*(m+1) = m*N+k+(N-k) := by rw [Nat.mul_succ,mul_comm N m]; omega
    rw [e,pow_add,← mul_assoc]
    exact mul_mem H (pow_mem hs _)
  have h₁ := capped V φ hc t ht hu
  have h₂ := capped V φ hc (n := N*(m+1)) (u := 0) t ht (by rw [zero_mul]; exact V.zero_mem)
  have eq := h₁.div h₂
  rw [add_zero,mul_div_mul_right _ _ (pow_ne_zero _ (inv_ne_zero hn))] at eq
  rw [H,map_add,← RingHom.comp_apply f C,he,source,← pow_mul]
  exact eq

end Growth
end
end ConjectureE.Implicit
