import ConjectureE.Ultra.SquareProjection

/-! # An auxiliary-function criterion for nonvanishing on Frobenius fixed points -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane
variable {F R : Type} [Field F] [CommRing R] [Algebra F[X] R] (b : PowerBasis F[X] R)

open scoped TensorProduct
variable {S : Type} [CommRing S]

omit [Algebra F[X] R] in
theorem weight_change {g v z w : S} {m : ℕ} (hw : w ∈ Ideal.span {g,v})
    (hz : g^m ∣ v^m*z) : g^m ∣ w^(m+m)*z := by
  let I := Ideal.span {g^m,v^m}
  have he : w^(m+m) ∈ I := by
    obtain ⟨a,c,rfl⟩ := Ideal.mem_span_pair.mp hw
    apply I.add_pow_mem_of_pow_mem_of_le (m := m) (n := m) _ _ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left I _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left I _ (Ideal.subset_span (by simp))
  obtain ⟨a,c,h⟩ := Ideal.mem_span_pair.mp he
  rw [← h,add_mul,mul_assoc c]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right hz _)

def Small (f g : R →+* S) :=
  ∃ K : ℕ, ∀ {ι : Type} [Fintype ι] (u v : ι → R) {B m : ℕ},
    (∀ i, Bound b B (v i)) → B+K < m →
      (f (x F R) - g (x F R))^m ∣ ∑ i, f (u i)*g (v i) →
        ∑ i, f (u i)*g (v i) = 0

variable [Algebra F R] [IsScalarTower F F[X] R]
    [IsDomain R] [CharZero F] [IsDomain (R ⊗[F] R)]

/-- A pair of maps which is generic on the two abscissae, but has
small degree relative to the second point, cannot exclude a fixed
nonempty open of the curve from its coincidence locus. -/
theorem avoids (π : R ⊗[F] R →+* S)
    (hinj : Function.Injective (π.comp (coordinates F R)))
    (small : Small b (π.comp (left F R).toRingHom) (π.comp (right F R).toRingHom))
    {w : R} (hw : w ≠ 0) :
    π (left F R w) ∉ Ideal.span {π (gap F (x F R)), π (right F R b.gen - left F R b.gen)} := by
  intro h
  obtain ⟨K,hK⟩ := small
  obtain ⟨B,m,hB,hm⟩ := LocalPoints.Plane.choose_order _ K b.dim_pos
  obtain ⟨D,hD⟩ := tangent b
  obtain ⟨A,c,ne,hd⟩ := auxiliary_order b D hm
  let a := (D (x F R))^(LocalPoints.loss m)
  have he : gap F (x F R)^m ∣
      (right F R b.gen - left F R b.gen)^m * (left F R a * auxiliary b c) := by
    dsimp only [a]
    rw [map_pow,mul_left_comm]
    exact hd
  have H := _root_.map_dvd π he
  rw [map_pow,map_mul,map_pow] at H
  have HH := weight_change h H
  let r := w^(m+m) * a
  have heq : π (left F R r * auxiliary b c) =
      (π (left F R w))^(m+m) * π (left F R a * auxiliary b c) := by
    simp only [r,map_mul,map_pow,mul_assoc]
  rw [← heq] at HH
  let u := fun i : Block b.dim A => r * term b i
  let v := row b c
  have e : π (left F R r * auxiliary b c) =
      ∑ i, (π.comp (left F R).toRingHom) (u i) * (π.comp (right F R).toRingHom) (v i) := by
    rw [auxiliary,Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_tmul F,← mul_assoc,← map_mul,map_mul]
    rfl
  have hf : π (left F R r * auxiliary b c) = 0 := by
    rw [e]
    apply hK u v (fun _ => combination_bound b _) hB
    rw [← e]
    simpa only [gap,map_sub,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] using HH
  have hi : Function.Injective (left F R) :=
    Algebra.TensorProduct.includeLeft_injective (algebraMap F R).injective
  apply mul_ne_zero ((map_ne_zero_iff (left F R) hi).mpr (show r ≠ 0 from
    mul_ne_zero (pow_ne_zero _ hw) (pow_ne_zero _ (hD.trans_ne (separant_ne b)))))
    (auxiliary_ne b ne)
  exact injective_square b π hinj (hf.trans (map_zero π).symm)

end Plane
end
end ConjectureE.Ultra
