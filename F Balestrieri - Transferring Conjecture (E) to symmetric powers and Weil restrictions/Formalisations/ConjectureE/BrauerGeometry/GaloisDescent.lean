import ConjectureE.BrauerGeometry.GaloisInvariants

/-! # Projective descent of homogeneous systems with a semilinear action -/

open Module MvPolynomial
namespace ConjectureE.Gabber.Param.Veronese
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] {m d n : ℕ}
    {ι : Type} {G : Fin (d+1) → MvPolynomial (Fin (m+1)) L}

def ImageVector (G : Fin (d+1) → MvPolynomial (Fin (m+1)) L)
    (φ : L →+* K) (z : Fin (d+1) → K) : Prop :=
  ∃ x : Fin (m+1) → K, x ≠ 0 ∧ ∃ a : Kˣ, z = a.val • values G φ x

variable {D : Fin (d+1) → MvPolynomial (Fin (m+1)) F}

theorem image_eq {A B : Matrix (Fin (m+1)) (Fin (m+1)) L} (hA : A * B = 1) (hB : B * A = 1)
    {c : L} (hc : c ≠ 0)
    (e : ∀ i, MvPolynomial.map (algebraMap F L) (D i) = c • linearSub A (G i))
    (φ : L →+* K) (z : Fin (d+1) → K) :
    ImageVector G φ z ↔ ImageVector D (φ.comp (algebraMap F L)) z := by
  let u := Units.mk0 (φ c) ((map_ne_zero φ).mpr hc)
  have va (x : Fin (m+1) → K) : values D (φ.comp (algebraMap F L)) x =
      u.val • values G φ ((φ.mapMatrix A).mulVec x) := by
    rw [← values_mapped]
    funext i
    rw [Pi.smul_apply,values,values,mapped,e,eval₂Hom_smul,eval_linear]
    rfl
  have inv (x : Fin (m+1) → K) : (φ.mapMatrix A).mulVec ((φ.mapMatrix B).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec,← map_mul,hA,map_one,Matrix.one_mulVec]
  have inv' (x : Fin (m+1) → K) : (φ.mapMatrix B).mulVec ((φ.mapMatrix A).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec,← map_mul,hB,map_one,Matrix.one_mulVec]
  constructor
  · rintro ⟨x,hx,a,rfl⟩
    refine ⟨(φ.mapMatrix B).mulVec x,fun h => hx ?_,a*u⁻¹,?_⟩
    · exact (inv x).symm.trans (by rw [h,Matrix.mulVec_zero])
    rw [va,inv,Units.val_mul,← mul_smul,mul_assoc,Units.inv_mul,mul_one]
  rintro ⟨x,hx,a,rfl⟩
  refine ⟨(φ.mapMatrix A).mulVec x,fun h => hx ?_,a*u,?_⟩
  · exact (inv' x).symm.trans (by rw [h,Matrix.mulVec_zero])
  rw [va,Units.val_mul,mul_smul]

variable [Infinite L] [FiniteDimensional F L] [IsGalois F L]

/-- Galois descent of the homogeneous system. After descent its
projective image agrees on points over every extension of L. -/
theorem Family.descend (H : Family G n) (hfull : Full G n)
    (T : Gal(L/F) → (Fin (m+1) → L) → (Fin (m+1) → L))
    (hid : ∀ x, T 1 x = x) (hcomp : ∀ σ τ x, T (σ * τ) x = T σ (T τ x))
    (hadd : ∀ σ x y, T σ (x+y) = T σ x + T σ y)
    (hsmul : ∀ σ (a : L) x, T σ (a • x) = σ a • T σ x)
    (he : ∀ σ, ∃ a : Lˣ, ∀ x i, eval (T σ x) (G i) = a.val * σ (eval x (G i))) :
    ∃ D : Fin (d+1) → MvPolynomial (Fin (m+1)) F, Family D n ∧
      ∀ (K : Type) [Field K] (φ : L →+* K) (z : Fin (d+1) → K),
        ImageVector G φ z ↔ ImageVector D (φ.comp (algebraMap F L)) z := by
  let r := Pi.basisFun L (Fin (m+1))
  have h : Semilinear T := ⟨hid,hcomp,hadd,hsmul⟩
  obtain ⟨b,hb⟩ := h.fixed_basis r
  obtain ⟨c,hc,D,hD⟩ := H.invariant h b hb he
  refine ⟨D,(H.descend_basis hfull b hc hD).1,fun K _ φ z => ?_⟩
  exact image_eq (B := b.toMatrix r)
    (by rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self])
    (by rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self]) hc hD φ z

end
end ConjectureE.Gabber.Param.Veronese
