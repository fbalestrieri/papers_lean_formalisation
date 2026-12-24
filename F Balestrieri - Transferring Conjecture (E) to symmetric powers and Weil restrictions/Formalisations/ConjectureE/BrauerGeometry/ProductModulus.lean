import ConjectureE.ComparisonTheory.TracePrimePurity
import ConjectureE.GeometricCohomology.DivideSupported
import ConjectureE.GeometricCohomology.Restriction.RelativeVanishing

/-! # Passage from prime coefficients to arbitrary finite coefficients with support -/

open CategoryTheory TopologicalSpace Topology Filter
namespace ConjectureE.BrauerGeometry.Ordered.Topological
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open GeometricCohomology GeometricCohomology.Node
open Cohomology Excision
open Subdivision hiding sub
open scoped Simplicial

open CategoryTheory.Limits AlgebraicTopology
attribute [local instance high] Submodule.module Submodule.Quotient.module

variable {X Y B C : TopCat.{0}} {f : X ⟶ B} {s : B ⟶ X}
    {K : Type} [CommRing K] {n r : ℕ}

open Purity SupportVariation
variable {i : Y ⟶ X}
theorem supported_zero {i : Y ⟶ X} (hi : Function.Injective i)
    (hs : Function.Surjective (restrict i K r)) (hj : Function.Injective (restrict i K (r+1))) :
    Subsingleton (Relative (push i) K (r+1)) := by
  have H (u : Relative (push i) K (r+1)) : u = 0 := by
    apply forgetRel_injective (n := r) (extend_singular hi K _) hs
    rw [map_zero]
    apply hj
    rw [map_zero]
    exact (exact_restriction (n := (r+1)) (extend_singular hi K _) _).mpr ⟨u,rfl⟩
  exact ⟨fun u v => (H u).trans (H v).symm⟩

/-- Successive division by prime factors of the modulus preserves
support, since singular cochains with integral values have no torsion. -/
theorem supported_integral (hi : Function.Injective i)
    (h : ∀ ℓ : ℕ, ℓ.Prime → Subsingleton (Relative (push i) (ZMod ℓ) (r+1))) (hn : 0 < n)
    (x : SC X ℤ (r+1)) (t : SC X ℤ (r+2)) (hx : cut i ℤ (r+1) x = 0)
    (he : d (chains X) ℤ (r+1) (r+2) x = (n : ℤ) • t) :
    ∃ (y : SC X ℤ r) (z : SC X ℤ (r+1)), cut i ℤ r y = 0 ∧
      x = d (chains X) ℤ r (r+1) y + (n : ℤ) • z := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h₁ : n = 1
    · exact ⟨0,x,map_zero _,by simp [h₁]⟩
    obtain ⟨ℓ,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
    let m := n / ℓ
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hnm : n = ℓ * m := (Nat.mul_div_cancel' hd).symm
    have hℓ := hp.ne_zero
    rw [hnm,Nat.cast_mul,mul_smul] at he
    have h₀ : d (chains X) (ZMod ℓ) (r+1) (r+2) (reduceCochain ℓ x) = 0 := by
      rw [reduceCochain,d_map,he,map_smulₛₗ,map_natCast,ZMod.natCast_self,zero_smul]
    have h₁ : cut i (ZMod ℓ) (r+1) (reduceCochain ℓ x) = 0 := by rw [← reduce_cut,hx,map_zero]
    let u : rCycles (push i) (ZMod ℓ) (r+1) := ⟨reduceCochain ℓ x,h₀,h₁⟩
    obtain ⟨y,hy,ey⟩ := (rCls_zero u).mp ((h ℓ hp).elim _ _)
    change SC X (ZMod ℓ) r at y
    change cut i (ZMod ℓ) r y = 0 at hy
    change d (chains X) (ZMod ℓ) r (r+1) y = reduceCochain ℓ x at ey
    obtain ⟨a,ha,ea⟩ := lift_supported hℓ hi hy
    have e : reduceCochain ℓ (x - d (chains X) ℤ r (r+1) a) = 0 := by
      rw [map_sub,sub_eq_zero,← ey,← ea,reduceCochain,d_map]
    obtain ⟨b,hb⟩ := divide_cochain hℓ e
    have eb : cut i ℤ (r+1) b = 0 := by
      apply cancel_cochain hℓ
      rw [← map_smul,← hb,map_sub,hx,cut_deriv,ha,Subdivision.deriv,map_zero,sub_zero]
    have db : d (chains X) ℤ (r+1) (r+2) b = (m : ℤ) • t := by
      apply sub_eq_zero.mp
      apply cancel_cochain hℓ
      rw [smul_sub,← map_smul,← hb,map_sub,Cohomology.d_d,he,sub_zero,sub_self]
    obtain ⟨w,z,hw,ew⟩ := ih m (Nat.div_lt_self hn hp.one_lt) hm b eb db
    refine ⟨a + (ℓ : ℤ) • w,z,by rw [map_add,map_smul,ha,hw,smul_zero,add_zero],?_⟩
    rw [hnm,Nat.cast_mul,mul_smul,map_add,map_smul,sub_eq_iff_eq_add'.mp hb,ew,smul_add,add_assoc]

theorem supported_modulus (hi : Function.Injective i)
    (h : ∀ ℓ : ℕ, ℓ.Prime → Subsingleton (Relative (push i) (ZMod ℓ) (r+1))) (hn : 0 < n) :
    Subsingleton (Relative (push i) (ZMod n) (r+1)) := by
  have H (u : Relative (push i) (ZMod n) (r+1)) : u = 0 := by
    obtain ⟨z,rfl⟩ := (rBoundaries _ _ _).mkQ_surjective u
    apply (rCls_zero z).mpr
    have hz : cut i (ZMod n) (r+1) z.val = 0 := z.property.2
    obtain ⟨x,hx,ex⟩ := lift_supported hn.ne' hi hz
    have e : reduceCochain n (d (chains X) ℤ (r+1) (r+2) x) = 0 := by
      rw [reduceCochain,← d_map]
      exact (congrArg (d (chains X) (ZMod n) (r+1) (r+2)) ex).trans z.property.1
    obtain ⟨t,ht⟩ := divide_cochain hn.ne' e
    obtain ⟨y,w,hy,ey⟩ := supported_integral hi h hn x t hx ht
    refine ⟨reduceCochain n y,?_,?_⟩
    · change cut i (ZMod n) r (reduceCochain n y) = 0
      rw [← reduce_cut,hy,map_zero]
    change d (chains X) (ZMod n) r (r+1) (reduceCochain n y) = z.val
    rw [← ex,ey,map_add,map_smulₛₗ,map_natCast,ZMod.natCast_self,zero_smul,add_zero,
      reduceCochain,d_map]
  exact ⟨fun u v => (H u).trans (H v).symm⟩

theorem supported_low [MetrizableSpace X] {U : Opens X} (h : SmoothSupport U 4)
    (hn : 0 < n) (hr : r ≤ 2) :
    Subsingleton (Relative (push (includeOpen U)) (ZMod n) (r+1)) := by
  apply supported_modulus Subtype.val_injective _ hn
  intro ℓ hℓ
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  apply supported_zero Subtype.val_injective (h.bijective _ _ hr).2
  rcases Nat.eq_or_lt_of_le hr with rfl|e
  · exact ComparisonTheory.Trace.Betti.smooth_three h _
  exact (h.bijective _ _ e).1

theorem purity [MetrizableSpace X] {U : Opens X} (h : SmoothSupport U 4)
    (hn : 0 < n) (hr : 0 < r) (hr' : r ≤ 2) :
    Function.Bijective (restrict (includeOpen U) (ZMod n) r) := by
  cases r with
  | zero => omega
  | succ r =>
    exact ⟨Lefschetz.Weak.restrict_injective Subtype.val_injective
      (supported_low h hn (show r ≤ 2 by omega)),
      Lefschetz.Weak.restrict_surjective Subtype.val_injective (supported_low h hn hr')⟩

end
end ConjectureE.BrauerGeometry.Ordered.Topological
