import ConjectureEGeometry.WeilAffineCounit

/-! # Affine test schemes and evaluation of the universal point -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureEGeometry.WeilAffine
noncomputable section
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {ι : Type u} [Fintype ι] (b : Module.Basis ι k K)
  {A : Type u} [CommRing A] [Algebra K A]
  {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- R-valued points of a k-scheme with fixed structure map. -/
abbrev SchemePoints {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) (R : Type u) [CommRing R] [Algebra k R] :=
  {f : Spec (.of R) ⟶ Y // f ≫ p = scalarMap (k := k) R}

def specPoints : (R →ₐ[k] S) ≃ SchemePoints (scalarMap (k := k) R) S where
  toFun f := ⟨Spec.map (CommRingCat.ofHom f.toRingHom), by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext f.comp_algebraMap)⟩
  invFun x :=
    { __ := (Spec.preimage x.val).hom
      commutes' := fun c => by
        have eq := x.property
        rw [← Spec.map_preimage x.val] at eq
        change Spec.map _ ≫ Spec.map _ = Spec.map _ at eq
        rw [← Spec.map_comp] at eq
        exact congrArg (fun m : CommRingCat.of k ⟶ .of S => m.hom c) (Spec.map_injective eq) }
  left_inv f := by ext a; exact congrArg (fun m : CommRingCat.of R ⟶ .of S => m.hom a) (Spec.preimage_map _)
  right_inv x := Subtype.ext (Spec.map_preimage x.val)

/-- Scalar extension of an affine test point expressed using the tensor product. -/
def tensorTest {Y : Scheme.{u}} {p : Y ⟶ Spec (.of k)} (x : SchemePoints p R) :
    Spec (.of (K ⊗[k] R)) ⟶ pullback p (scalarMap (k := k) K) :=
  pullback.lift ((tensorSchemeIso (k := k) (K := K) R).hom ≫ pullback.fst _ _ ≫ x.val)
    (scalarMap (k := K) (K ⊗[k] R)) (by
      rw [Category.assoc, Category.assoc, x.property, pullback.condition, ← Category.assoc, tensorSchemeIso_snd])

@[reassoc] theorem tensorTest_snd {Y : Scheme.{u}} {p : Y ⟶ Spec (.of k)} (x : SchemePoints p R) :
    tensorTest (K := K) x ≫ pullback.snd _ _ = scalarMap (k := K) (K ⊗[k] R) := pullback.lift_snd _ _ _

@[reassoc] theorem tensorTest_spec (f : S →ₐ[k] R) :
    tensorTest (K := K) (specPoints f) = (tensorSchemeIso (k := k) (K := K) R).hom ≫ changeTest (K := K) f := by
  apply pullback.hom_ext
  · rw [tensorTest, pullback.lift_fst, Category.assoc, changeTest, pullback.lift_fst]
    rfl
  · rw [tensorTest_snd, Category.assoc, changeTest, pullback.lift_snd, tensorSchemeIso_snd]

@[reassoc] theorem evaluation_tensorTest (f : affineRing b A →ₐ[k] R) :
    tensorTest (K := K) (specPoints f) ≫ schemeEvaluation b A = Spec.map (CommRingCat.ofHom (affinePoints b A f).toRingHom) := by
  rw [tensorTest_spec, changeTest_tensor, Category.assoc]
  have he : (tensorSchemeIso (k := k) (K := K) (affineRing b A)).hom ≫ schemeEvaluation b A =
      Spec.map (CommRingCat.ofHom (universalValue b A).toRingHom) := by
    simp [tensorSchemeIso,schemeEvaluation,universalValue]
  rw [he, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (DFunLike.congr_fun (affinePoints_natural b A (AlgHom.id _ _) f) a).symm

end
end ConjectureEGeometry.WeilAffine
