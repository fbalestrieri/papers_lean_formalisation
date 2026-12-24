import ConjectureE.Ultra.PlaneHeight

/-! # The off-diagonal in a plane curve fibre -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane
variable {F R : Type} [Field F] [CommRing R] [Algebra F[X] R] (b : PowerBasis F[X] R)

variable {T : Type} [CommRing T]

theorem relation (f : R →+* T) :
    eval (f b.gen) (b.minpolyGen.map (f.comp (base F R))) = 0 := by
  have H := congrArg f b.aeval_minpolyGen
  rw [map_zero,aeval_def,eval₂_eq_eval_map] at H
  rw [← Polynomial.map_map,eval_map,eval₂_at_apply]
  exact H

variable [Nontrivial R]

/-- Divide the equation in the second coordinate by V-y. Its leading
coefficient is one, so only d-1 coefficients remain to be controlled. -/
theorem divided :
    ∃ Q : R[X], Q.Monic ∧ Q.natDegree + 1 = b.dim ∧
      b.minpolyGen.map (base F R) = (X-C b.gen)*Q := by
  have hr : IsRoot (b.minpolyGen.map (base F R)) b.gen := by
    rw [IsRoot.def,eval_map]
    exact b.aeval_minpolyGen
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hr
  have h := b.minpolyGen_monic.map (base F R)
  have h' := (monic_X_sub_C b.gen).of_mul_monic_left (hQ ▸ h)
  refine ⟨Q,h',?_,hQ⟩
  have e := b.minpolyGen_monic.natDegree_map (base F R)
  rw [hQ,(monic_X_sub_C b.gen).natDegree_mul h',natDegree_X_sub_C,
    b.natDegree_minpolyGen,add_comm] at e
  exact e

def topIndex : Fin b.dim := ⟨b.dim-1,Nat.sub_lt b.dim_pos Nat.one_pos⟩

theorem diagonal :
    ∃ t : Fin b.dim → R, t (topIndex b) = 1 ∧
      ∀ (T : Type) [CommRing T] (f g : R →+* T), f.comp (base F R) = g.comp (base F R) →
        (g b.gen - f b.gen) * (∑ i, f (t i) * g (b.basis i)) = 0 := by
  obtain ⟨Q,hQ,hd,h⟩ := divided b
  refine ⟨fun i => Q.coeff i.val,?_,?_⟩
  · dsimp only
    rw [show (topIndex b).val = Q.natDegree from
      (show b.dim-1 = Q.natDegree by omega)]
    exact hQ.coeff_natDegree
  intro T _ f g he
  have H := relation b g
  rw [← he,← Polynomial.map_map,h,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,eval_mul,eval_sub,eval_X,eval_C] at H
  have h' : (Q.map f).natDegree < b.dim := natDegree_map_le.trans_lt (by omega)
  rw [eval_eq_sum_range' h',← Fin.sum_univ_eq_sum_range] at H
  simpa only [b.coe_basis,map_pow,coeff_map] using H

end Plane
end
end ConjectureE.Ultra
