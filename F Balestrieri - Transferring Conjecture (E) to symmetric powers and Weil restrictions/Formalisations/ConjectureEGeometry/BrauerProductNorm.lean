import ConjectureEGeometry.BrauerAffineNorm

/-! # Determinant norms on products of finite free algebras

The factors may have different ranks. This is the norm computation for the
coordinate algebra of a finite discrete fibre, and for its affine étale tests.
-/

namespace ConjectureEGeometry.AffineNorm
noncomputable section
universe u v w
variable (R : Type u) [CommRing R]

private theorem norm_prod {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Module.Free R A] [Module.Free R B] [Module.Finite R A] [Module.Finite R B] (x : A × B) :
    Algebra.norm R x = Algebra.norm R x.1 * Algebra.norm R x.2 := by
  have h : Algebra.lmul R (A × B) x = (Algebra.lmul R A x.1).prodMap (Algebra.lmul R B x.2) := rfl
  rw [Algebra.norm_apply, h, LinearMap.det_prodMap]
  rfl

/-- The norm on any finite product of finite free algebras is the product
of the factor norms. -/
theorem norm_pi {ι : Type w} [Fintype ι] (A : ι → Type v)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [∀ i, Module.Free R (A i)]
    [∀ i, Module.Finite R (A i)] (x : ∀ i, A i) :
    Algebra.norm R x = ∏ i, Algebra.norm R (x i) := by
  classical
  revert A
  refine Fintype.induction_empty_option (P := fun (I : Type w) _ =>
    ∀ (A : I → Type v) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
      [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)] (x : ∀ i, A i),
      Algebra.norm R x = ∏ i, Algebra.norm R (x i)) ?_ ?_ ?_ ι
  · intro α β _ e ih A _ _ _ _ x
    letI := Fintype.ofEquiv β e.symm
    let g := (AlgEquiv.piCongrLeft R A e).symm
    rw [← Algebra.norm_eq_of_algEquiv g x, ih (fun i => A (e i)) (g x)]
    exact e.prod_comp (fun i => Algebra.norm R (x i))
  · intro A _ _ _ _ x
    rw [Subsingleton.elim x 1, map_one, Fintype.prod_empty]
  · intro α _ ih A _ _ _ _ x
    let g : (∀ i, A i) ≃ₐ[R] A none × (∀ i, A (some i)) :=
      AlgEquiv.ofRingEquiv (f := RingEquiv.piOptionEquivProd) (fun _ => rfl)
    rw [← Algebra.norm_eq_of_algEquiv g x, norm_prod R (g x), Fintype.prod_option]
    exact congrArg (Algebra.norm R (x none) * ·) (ih (fun i => A (some i)) (fun i => x (some i)))

end
end ConjectureEGeometry.AffineNorm
