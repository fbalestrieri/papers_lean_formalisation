import ConjectureE.SheafLift.CyclicFactors
import ConjectureE.SheafLift.CyclicLift

/-! # Norms and cyclic descent for sections on an étale torsor -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] inverse_additive inverse_left
variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E]

open Torsor
variable {X : Scheme.{0}} {A B : Ab X} {U T : X.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)} {i : T ⟶ U} [Fintype G]

def orbitSum (r : G → (T ⟶ T)) (A : Ab X) : Sec A T →+ Sec A T :=
  ∑ g, res A (r g)

omit [Group G] in
theorem orbit_apply (x : Sec A T) :
    orbitSum r A x = ∑ g, res A (r g) x := by
  simp [orbitSum]

omit [Group G] in
theorem orbit_natural (m : A ⟶ B) (x : Sec A T) :
    atTest m T (orbitSum r A x) = orbitSum r B (atTest m T x) := by
  simp only [orbit_apply,map_sum,natural]

theorem generator_pow {g : G} (gen : ∀ a, a ∈ Subgroup.zpowers g) (a : G) :
    ∃ j : ℕ, g^j = a :=
  (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (gen a))

theorem prefix_eq_orbit (g : G) (gen : ∀ a, a ∈ Subgroup.zpowers g) (x : Sec A T) :
    prefixSum r g x (orderOf g) = orbitSum r A x := by
  rw [orbit_apply,prefixSum]
  refine Finset.sum_bij (fun j _ => g^j) (fun j _ => Finset.mem_univ _)
    (fun a ha b hb => pow_injOn_Iio_orderOf (Finset.mem_range.mp ha)
      (Finset.mem_range.mp hb)) ?_ (fun _ _ => rfl)
  intro a _
  obtain ⟨j,rfl⟩ := generator_pow gen a
  exact ⟨_,Finset.mem_range.mpr (Nat.mod_lt j (orderOf_pos g)),pow_mod_orderOf g j⟩

variable (t : Torsor i r)
include t

theorem orbit_fixed (x : Sec A T) (g : G) :
    res A (r g) (orbitSum r A x) = orbitSum r A x := by
  rw [orbit_apply,map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (by intro h; rw [res_comp]; simp [t.mul])

theorem orbit_diff (x : Sec A T) (g : G) :
    orbitSum r A (res A (r g) x - x) = 0 := by
  rw [map_sub,sub_eq_zero,orbit_apply,orbit_apply]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (by intro h; rw [res_comp]; simp [t.mul])

theorem orbit_res (x : Sec A U) :
    orbitSum r A (res A i x) = Fintype.card G • res A i x := by
  simp only [orbit_apply,res_comp,t.over,Finset.sum_const,Finset.card_univ]

theorem gen_fixed (g : G) (gen : ∀ a, a ∈ Subgroup.zpowers g)
    (x : Sec A T) (h : res A (r g) x = x) (a : G) : res A (r a) x = x := by
  obtain ⟨j,rfl⟩ := generator_pow gen a
  induction j with
  | zero => rw [pow_zero,t.id,res_id]
  | succ j ih => rw [pow_succ,t.mul,← res_comp,h,ih]

theorem orbit_kernel [Injective A] (g : G) (gen : ∀ a, a ∈ Subgroup.zpowers g)
    (x : Sec A T) (h : orbitSum r A x = 0) : ∃ y, res A (r g) y - y = x := by
  have H := (prefix_eq_orbit g gen x).trans h
  choose f hf using generator_pow gen
  obtain ⟨y,hy⟩ := t.solve_one (fun a => prefixSum r g x (f a)) (by
    intro a b
    dsimp only
    rw [t.prefixSum_congr g x H (j := f (a*b)) (k := f a + f b)
      (by rw [pow_add,hf,hf,hf]),t.prefixSum_add,hf])
  refine ⟨y,(hy g).trans ?_⟩
  rw [t.prefixSum_congr g x H (j := f g) (k := 1) (by rw [hf,pow_one]),t.prefixSum_one]

theorem orbit_surj [Injective A] [IsCyclic G] [Nontrivial G] (x : Sec A U) :
    ∃ y, orbitSum r A y = res A i x := by
  let n := Fintype.card G
  have hn : 1 < n := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  haveI : NeZero n := ⟨by omega⟩
  let e : G ≃* Cyclic.Label n := mulEquivOfCyclicCardEq (by
    rw [Nat.card_congr (Multiplicative.toAdd : Cyclic.Label n ≃ ZMod n),
      Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card])
  obtain ⟨b,hb⟩ := t.solve_two
    (fun g h => Cyclic.carry (e g) (e h) • res A i x) (by
      intro g h l
      dsimp only
      rw [map_nsmul,res_comp,t.over,map_mul,map_mul,← add_smul,← add_smul,
        Cyclic.carry_assoc])
  obtain ⟨h,hh⟩ := e.surjective (Multiplicative.ofAdd 1)
  have he : Cyclic.digit (e h) = 1 := by
    rw [hh]
    exact (ZMod.val_one_eq_one_mod n).trans (Nat.mod_eq_of_lt hn)
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (g : G) _ => hb g h)
  have perm : ∑ g, b (g*h) = ∑ g, b g :=
    Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,perm,add_sub_cancel_left,
    ← Finset.sum_smul,Cyclic.sum_carry,he,one_smul] at eq
  exact ⟨b h,(orbit_apply _).trans eq⟩

end
end ConjectureE.SheafLift.Third
