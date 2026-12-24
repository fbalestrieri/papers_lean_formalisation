import ConjectureE.SheafLift.TorsorClasses

/-! # Cyclic descent from a lift and a single difference -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {A : Ab X} {U T : X.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)} {i : T ⟶ U}

namespace Torsor

/-- Prefix sums of an orbit give the only possible crossed homomorphism
with prescribed value on the generator. -/
def prefixSum (r : G → (T ⟶ T)) (g : G) (b : Sec A T) (m : ℕ) : Sec A T :=
  ∑ j ∈ Finset.range m, res A (r (g ^ j)) b

variable (t : Torsor i r)
include t

theorem prefixSum_add (g : G) (b : Sec A T) (j k : ℕ) :
    prefixSum r g b (j+k) = prefixSum r g b j + res A (r (g^j)) (prefixSum r g b k) := by
  simp only [prefixSum, Finset.sum_range_add, map_sum, res_comp, pow_add,t.mul]

theorem prefixSum_one (g : G) (b : Sec A T) : prefixSum r g b 1 = b := by
  simp [prefixSum,t.id,res_id]

theorem prefixSum_step (g : G) (y : Sec (one A) T) (b : Sec (mid A) T)
    (hb : atTest (step A) T b = res (one A) (r g) y - y) (m : ℕ) :
    atTest (step A) T (prefixSum r g b m) = res (one A) (r (g^m)) y - y := by
  induction m with
  | zero => simp [prefixSum,t.id,res_id]
  | succ m ih =>
    rw [t.prefixSum_add,t.prefixSum_one,map_add,ih,natural,hb,map_sub,res_comp,
      pow_succ,t.mul]
    abel

theorem prefixSum_multiple (g : G) (b : Sec A T) (d : ℕ)
    (hb : res A (r (g^d)) b = b) (j : ℕ) :
    prefixSum r g b (d*j) = j • prefixSum r g b d := by
  have fix : res A (r (g^d)) (prefixSum r g b d) = prefixSum r g b d := by
    unfold prefixSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [res_comp,← t.mul,← pow_add,add_comm,pow_add,t.mul,← res_comp,hb]
  induction j with
  | zero => simp [prefixSum]
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm, t.prefixSum_add, ih, map_nsmul, fix, succ_nsmul, add_comm]

theorem prefixSum_congr (g : G) (b : Sec A T) (h : prefixSum r g b (orderOf g) = 0)
    {j k : ℕ} (e : g^j = g^k) : prefixSum r g b j = prefixSum r g b k := by
  have hm (n : ℕ) : prefixSum r g b n = prefixSum r g b (n % orderOf g) := by
    have H := t.prefixSum_multiple g b (orderOf g)
      (by rw [pow_orderOf_eq_one,t.id,res_id]) (n / orderOf g)
    rw [h,smul_zero] at H
    exact (congrArg (prefixSum r g b) (Nat.mod_add_div n (orderOf g)).symm).trans
      (by rw [t.prefixSum_add,H,map_zero,add_zero])
  exact (hm j).trans ((congrArg (prefixSum r g b) (show j % orderOf g = k % orderOf g
    from pow_eq_pow_iff_modEq.mp e)).trans (hm k).symm)

/-- To descend a class killed by n, it suffices to lift a section and one
generator difference at a level whose degree is multiplied by n in the cover. -/
theorem cyclic_lift [Finite G] (g : G) (gen : ∀ a, a ∈ Subgroup.zpowers g)
    {z : Sec (two A) U} (y : Sec (one A) T) (b : Sec (mid A) T)
    (hy : atTest (last A) T y = res (two A) i z)
    (hb : atTest (step A) T b = res (one A) (r g) y - y)
    (d n : ℕ) (ho : orderOf g = d*n)
    (ky : res (one A) (r (g^d)) y = y) (kb : res (mid A) (r (g^d)) b = b)
    (kill : ∀ a : Sec A T, n • a = 0) : Lifts A z := by
  have h : prefixSum r g b (orderOf g) = 0 := by
    obtain ⟨a,ha⟩ := step_exact A (prefixSum r g b d) (by rw [t.prefixSum_step g y b hb,ky,sub_self])
    rw [ho,t.prefixSum_multiple g b d kb,← ha,← map_nsmul,kill,map_zero]
  have rep (a : G) : ∃ j : ℕ, g^j = a :=
    (Submonoid.mem_powers_iff _ _).mp ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (gen a))
  choose f hf using rep
  apply t.lift
  refine ⟨y,fun a => prefixSum r g b (f a),hy,fun a => ?_,fun a c => ?_⟩
  · rw [t.prefixSum_step g y b hb,hf]
  · have H := t.prefixSum_congr g b h (j := f (a*c)) (k := f a + f c)
      (by rw [pow_add,hf,hf,hf])
    change atTest (Injective.ι A) T 0 = prefixSum r g b (f a) +
      res _ (r a) (prefixSum r g b (f c)) - prefixSum r g b (f (a*c))
    rw [H,t.prefixSum_add,hf,sub_self,map_zero]

end Torsor

end
end ConjectureE.SheafLift
