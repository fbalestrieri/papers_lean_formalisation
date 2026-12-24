import ConjectureE.Ultra.UltraPlaneModel

/-! # Uniform power-basis bounds in the plane models -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane.Model

variable {ι : Type} {U : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)]
    {R : Type} [CommRing R] [Algebra (Product U F)[X] R]
    {b : PowerBasis (Product U F)[X] R} (M : Model U F b)

abbrev baseMap := map U (fun i => base (F i) (M.S i))

theorem base_injective : Function.Injective M.baseMap := by
  apply map_injective
  intro i p q h
  exact (coef_base (M.basis i) p).symm.trans
    ((congrArg (coef (M.basis i) (firstIndex (M.basis i))) h).trans (coef_base (M.basis i) q))

theorem f_base (P : (Product U F)[X]) :
    M.f (base (Product U F) R P) = M.baseMap (standard U F P) :=
  DFunLike.congr_fun M.base_eq P

theorem f_x : M.f (x (Product U F) R) = Ultra.mk U M.S (fun i => x (F i) (M.S i)) := by
  rw [x,M.f_base,standard_X]
  rfl

abbrev basisAt (j : Fin b.dim) (i : ι) :=
  (M.basis i).basis (Fin.cast (M.dim i).symm j)

theorem f_basis (j : Fin b.dim) : M.f (b.basis j) = Ultra.mk U M.S (M.basisAt j) := by
  rw [b.basis_eq_pow,map_pow,M.gen,← map_pow]
  exact congrArg (Ultra.mk U M.S) (funext fun i => ((M.basis i).basis_eq_pow (Fin.cast (M.dim i).symm j)).symm)

theorem bound {a : R} {n : ℕ} (h : Bound b n a) {v : ∀ i, M.S i}
    (hv : M.f a = Ultra.mk U M.S v) :
    ∀ᶠ i in U, Bound (M.basis i) n (v i) := by
  choose Q hQ dQ _ using fun j => standard_coord U F (coef b j a)
  let t (j : Fin b.dim) (i : ι) := base (F i) (M.S i) (Q j i) * M.basisAt j i
  have he : Ultra.mk U M.S v = Ultra.mk U M.S (∑ j, t j) := by
    rw [← hv,← expand b a,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,M.f_base,hQ,M.f_basis]
    change Ultra.mk U M.S _ * Ultra.mk U M.S _ = _
    rw [← map_mul]
    rfl
  filter_upwards [(eq_iff U M.S).mp he,eventually_all.mpr dQ] with i hi hd
  rw [hi,Finset.sum_apply]
  apply Bound.sum
  intro j _
  have hb : Bound (M.basis i) (n+0) (t j i) :=
    (bound_basis _ _).mul_base ((hd j).trans (h j))
  exact hb

theorem uniform :
    ∃ K : ℕ, ∀ᶠ i in U, ∀ {a c : M.S i} {n m : ℕ},
      Bound (M.basis i) n a → Bound (M.basis i) m c →
        Bound (M.basis i) (n+m+K) (a*c) := by
  obtain ⟨K,hK⟩ := mul_cost b
  have he (j l : Fin b.dim) :
      ∀ᶠ i in U, Bound (M.basis i) K (M.basisAt j i * M.basisAt l i) := by
    refine M.bound ((hK (bound_basis b j) (bound_basis b l)).mono (show 0 + 0 + K ≤ K by omega))
      (v := fun i => M.basisAt j i * M.basisAt l i) ?_
    rw [map_mul,M.f_basis,M.f_basis,← map_mul]
    rfl
  refine ⟨K,?_⟩
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr (he j)] with i hi a c n m ha hc
  apply mul_bound (M.basis i) _ ha hc
  intro j l
  exact hi (Fin.cast (M.dim i) j) (Fin.cast (M.dim i) l)

end Plane.Model
end
end ConjectureE.Ultra
