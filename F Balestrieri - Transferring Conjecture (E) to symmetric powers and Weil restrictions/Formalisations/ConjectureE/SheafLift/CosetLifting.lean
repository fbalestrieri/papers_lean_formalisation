import Mathlib.GroupTheory.IndexNormal
import ConjectureE.SheafLift.CyclicThree

/-! # Lifting multiples by summing over cosets -/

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

variable {X : Scheme.{0}} {A B : Ab X} {U T : X.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)} {i : T ⟶ U} [Finite G]

theorem index_lift (t : Torsor i r) (H : Subgroup G) (m : A ⟶ B) (z : Sec B U)
    (y : Sec A T) (hy : atTest m T y = res _ i z)
    (fix : ∀ a ∈ H, res _ (r a) y = y) :
    ∃ x, atTest m U x = H.index • z := by
  letI := Fintype.ofFinite (G ⧸ H)
  haveI := t.surj
  choose s hs using QuotientGroup.mk_surjective (s := H)
  have co (a b : G) (e : (a : G ⧸ H) = b) : res _ (r a) y = res _ (r b) y := by
    have q := fix _ (QuotientGroup.eq.mp e)
    exact (congrArg (res _ (r a)) q.symm).trans (by
      rw [res_comp,← t.mul,mul_inv_cancel_left])
  let S := ∑ q : G ⧸ H, res _ (r (s q)) y
  have inv (g : G) : res _ (r g) S = S := by
    unfold S
    rw [map_sum]
    apply Fintype.sum_equiv (MulAction.toPerm g)
    intro q
    rw [res_comp,← t.mul]
    apply co
    rw [hs]
    change g • (s q : G ⧸ H) = g • q
    rw [hs]
  obtain ⟨x,hx⟩ := t.fixed S inv
  refine ⟨x,res_injective _ i ?_⟩
  rw [← natural,hx]
  simp only [S,map_sum,natural,hy,res_comp,t.over,Finset.sum_const,Finset.card_univ,
    map_nsmul,H.index_eq_card,Nat.card_eq_fintype_card]

theorem sylow_lift (t : Torsor i r) (m : A ⟶ B) (z : Sec B U)
    (lift : ∀ (p : ℕ), Nat.Prime p → ∀ H : Sylow p G,
      ∃ y : Sec A T, atTest m T y = res _ i z ∧ ∀ a ∈ H.toSubgroup, res _ (r a) y = y) :
    ∃ x, atTest m U x = z := by
  let R := (atTest m U).range
  let q := QuotientAddGroup.mk' R
  change z ∈ R
  rw [← QuotientAddGroup.eq_zero_iff]
  change q z = 0
  have one : addOrderOf (q z) = 1 := by
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    letI : Fact p.Prime := ⟨hp⟩
    let H : Sylow p G := Classical.arbitrary _
    obtain ⟨y,hy,fix⟩ := lift p hp H
    have e : H.toSubgroup.index • z ∈ R := index_lift t H.toSubgroup m z y hy fix
    apply H.not_dvd_index
    apply hd.trans
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr e
  simpa only [one,one_smul] using addOrderOf_nsmul_eq_zero (q z)

theorem index_prime {p n : ℕ} [hp : Fact p.Prime] (hG : Nat.card G = p^(n+1)) :
    ∃ H : Subgroup G, Nat.card H = p^n ∧ H.index = p ∧ H.Normal := by
  obtain ⟨H,hH⟩ := Sylow.exists_subgroup_card_pow_prime p (G := G) (n := n)
    (by rw [hG,pow_succ]; exact dvd_mul_right _ _)
  have he := H.index_mul_card
  rw [hH,hG,pow_succ'] at he
  have he := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos n) he
  refine ⟨H,hH,he,Subgroup.normal_of_index_eq_minFac_card ?_⟩
  rw [he,hG,hp.out.pow_minFac (Nat.succ_ne_zero _)]

end
end ConjectureE.SheafLift.Third
