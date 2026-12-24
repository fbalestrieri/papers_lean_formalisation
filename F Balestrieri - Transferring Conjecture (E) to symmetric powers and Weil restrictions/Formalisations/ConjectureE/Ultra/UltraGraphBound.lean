import ConjectureE.Ultra.UltraFrobenius

/-! # The degree estimate on the graph of Frobenius -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane
variable {F S : Type} [Field F] [CommRing S] [Algebra F[X] S] (b : PowerBasis F[X] S)

theorem low_degree {q m n : ℕ} (hq : 1 < q) (hn : n < q*m)
    {z : S} (hb : Bound b n z) (hd : (x F S - x F S ^ q)^m ∣ z) : z = 0 := by
  let P := ((X : F[X]) - X^q)^m
  have he : P.natDegree = q*m := by
    have H : (X : F[X]).natDegree < ((X : F[X])^q).natDegree := by simpa
    rw [show P = _ from rfl,natDegree_pow,natDegree_sub_eq_right_of_natDegree_lt H,natDegree_X_pow,
      Nat.mul_comm]
  apply b.basis.ext_elem
  intro i
  change coef b i z = coef b i 0
  rw [map_zero]
  by_contra hz
  have hdv : P ∣ coef b i z := by
    obtain ⟨a,rfl⟩ := hd
    refine ⟨coef b i a,?_⟩
    rw [← coef_mul_base]
    simp only [P,map_sub,map_pow,x]
  have h := (natDegree_le_of_dvd hdv hz).trans (hb i)
  rw [he] at h
  exact hn.not_ge h

theorem graph_degree [Nontrivial S] {q K A B m : ℕ}
    (mul : ∀ {a c : S} {n l : ℕ}, Bound b n a → Bound b l c → Bound b (n+l+K) (a*c))
    {I : Type} [Fintype I] (u v : I → S) (hu : ∀ i, Bound b A (u i))
    (hv : ∀ i, Bound b B (v i)) (hq : 1 < q) (hA : A+K < q) (hm : B+K < m)
    (hd : (x F S - x F S ^ q)^m ∣ ∑ i, u i * v i ^ q) :
    ∑ i, u i * v i ^ q = 0 := by
  have hn : A + q*(B+K) + K < q*m := by
    calc
      _ = q*(B+K) + (A+K) := by omega
      _ < q*(B+K) + q := Nat.add_lt_add_left hA _
      _ = q*(B+K+1) := (Nat.mul_succ ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hm
  exact low_degree b hq hn (Bound.sum _ _ fun i _ => mul (hu i) ((hv i).pow mul q)) hd

end Plane

namespace Plane.Model

variable {ι : Type} {U : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)]
    {R : Type} [CommRing R] [Algebra (Product U F)[X] R]
    {b : PowerBasis (Product U F)[X] R} (M : Model U F b)

variable [∀ i, Finite (F i)] [CharZero (Product U F)]

theorem graph_small : Small b M.f (M.frob.comp M.f) := by
  obtain ⟨K,hK⟩ := M.uniform
  refine ⟨K,?_⟩
  intro I _ u v B m hv hm hd
  obtain ⟨A,hA⟩ := finite_bound b u
  choose r hr using fun j => onto U M.S (M.f (u j))
  choose s hs using fun j => onto U M.S (M.f (v j))
  let t (j : I) (i : ι) := r j i * s j i ^ (Nat.card (F i))
  have he : (∑ j, M.f (u j) * M.frob.comp M.f (v j)) = Ultra.mk U M.S (∑ j, t j) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [RingHom.comp_apply,← hr,← hs,M.frob_mk,← map_mul]
    rfl
  rw [he] at hd ⊢
  obtain ⟨a,ha⟩ := hd
  obtain ⟨w,rfl⟩ := onto U M.S a
  rw [RingHom.comp_apply,M.f_x,M.frob_mk,← map_sub,← map_pow,← map_mul,eq_iff] at ha
  have br := eventually_all.mpr fun j => M.bound (hA j) (hr j).symm
  have bs := eventually_all.mpr fun j => M.bound (hv j) (hs j).symm
  apply (zero_iff U M.S).mpr
  filter_upwards [hK,ha,br,bs,large_card U F 1,large_card U F (A+K)] with i hi hd hr hs hq hq'
  rw [Finset.sum_apply] at hd ⊢
  exact graph_degree (M.basis i) hi (fun j => r j i) (fun j => s j i) hr hs hq hq' hm ⟨w i,hd⟩

open scoped TensorProduct

theorem avoids_ideal [Algebra (Product U F) R] [IsScalarTower (Product U F) (Product U F)[X] R]
    [IsDomain R] [IsDomain (R ⊗[Product U F] R)] {w : R} (hw : w ≠ 0) :
    M.f w ∉ Ideal.span {M.f (x (Product U F) R) - M.frob (M.f (x (Product U F) R)),
      M.frob (M.f b.gen) - M.f b.gen} :=
  coincidence b M.f (M.frob.comp M.f) M.frob_constant M.pair_injective M.graph_small hw

end Plane.Model

end
end ConjectureE.Ultra
