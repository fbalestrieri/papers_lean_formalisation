import ConjectureEGeometry.BrauerRepresentatives
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! # Finite relative products and points on split projective fibres

A compatible tuple of points determines a unique point on the relative
product. A fibre isomorphic to projective space admits a point over its field
of definition, obtained from the homogeneous point with all coordinates one.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.AuxiliaryProduct
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {Y : Scheme.{u}}

/-- Form the iterated fibre product over the supplied common base. -/
def product : {n : ℕ} → (Fin n → Over Y) → Over Y
  | 0, _ => Over.mk (𝟙 Y)
  | n+1, B => Over.mk (pullback.fst (B 0).hom (product (fun i : Fin n => B i.succ)).hom ≫ (B 0).hom)

/-- Projection from the product to each factor as a morphism over the base. -/
def projection : {n : ℕ} → (B : Fin n → Over Y) → (i : Fin n) → product B ⟶ B i
  | 0, _, i => i.elim0
  | n+1, B, i => Fin.cases (Over.homMk (pullback.fst (B 0).hom _) rfl)
      (fun j => Over.homMk (pullback.snd (B 0).hom (product (fun l : Fin n => B l.succ)).hom)
        pullback.condition.symm ≫ projection _ j) i

/-- The arrow to the fibre product determined by compatible arrows to its factors. -/
def lift {Q : Over Y} : {n : ℕ} → (B : Fin n → Over Y) → (∀ i, Q ⟶ B i) → (Q ⟶ product B)
  | 0, _, _ => Over.homMk Q.hom (Category.comp_id _)
  | n+1, B, v => by
    let l := lift (fun i : Fin n => B i.succ) (fun i => v i.succ)
    let t := pullback.lift (v 0).left l.left ((Over.w _).trans (Over.w l).symm)
    exact Over.homMk t (by change t ≫ pullback.fst _ _ ≫ _ = _; rw [pullback.lift_fst_assoc]; exact Over.w _)

@[simp, reassoc] theorem lift_projection {Q : Over Y} {n : ℕ} (B : Fin n → Over Y)
    (v : ∀ i, Q ⟶ B i) (i : Fin n) : lift B v ≫ projection B i = v i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Over.OverMorphism.ext (pullback.lift_fst ..)
    · apply Over.OverMorphism.ext
      change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ _ = _
      rw [pullback.lift_snd_assoc]
      exact congrArg (fun h => h.left) (ih (fun l => B l.succ) (fun l => v l.succ) j)

/-- Uniqueness in the universal property of the relative product. -/
theorem hom_ext {Q : Over Y} {n : ℕ} (B : Fin n → Over Y) (c d : Q ⟶ product B)
    (h : ∀ i, c ≫ projection B i = d ≫ projection B i) : c = d := by
  induction n with
  | zero =>
    apply Over.OverMorphism.ext
    simpa [product] using (Over.w c).trans (Over.w d).symm
  | succ n ih =>
    let tail := fun i : Fin n => B i.succ
    let r : product B ⟶ product tail := Over.homMk (pullback.snd (B 0).hom (product tail).hom)
      pullback.condition.symm
    have hr : c ≫ r = d ≫ r := by
      apply ih
      intro i
      simpa only [Category.assoc] using
        (show c ≫ r ≫ projection tail i = d ≫ r ≫ projection tail i from h i.succ)
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact congrArg (fun m => m.left) (h 0)
    · exact congrArg (fun m => m.left) hr

/-- Properties stable under identity, composition, and base change are
inherited by the morphism from the finite product to its base. -/
theorem property_product (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] {n : ℕ} (B : Fin n → Over Y) (hB : ∀ i, P (B i).hom) :
    P (product B).hom := by
  induction n with
  | zero => exact P.id_mem _
  | succ n ih =>
    apply P.comp_mem _ _ _ (hB 0)
    exact P.pullback_fst _ _ (ih _ (fun i => hB i.succ))

section ProjectivePoint
attribute [local instance] MvPolynomial.gradedAlgebra
variable (F : Type u) [Field F] (n : ℕ)

abbrev projGrading := MvPolynomial.homogeneousSubmodule (Fin (n+1)) F

private def constants : F →+* (projGrading F n 0) where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' x y := Subtype.ext (map_add _ x y)
  map_mul' x y := Subtype.ext (map_mul _ x y)

def projectiveStructure : Proj (projGrading F n) ⟶ Spec (.of F) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (constants F n))

private abbrev X₀ := MvPolynomial.X (R := F) (0 : Fin (n+1))
private def evalOne : Localization.Away (X₀ F n) →+* F :=
  IsLocalization.Away.lift (X₀ F n) (g := MvPolynomial.eval fun _ => (1 : F)) (by simp [X₀])

private def chartEvaluation : CommRingCat.of (HomogeneousLocalization.Away (projGrading F n)
    (X₀ F n)) ⟶ CommRingCat.of F := CommRingCat.ofHom ((evalOne F n).comp (algebraMap
      (HomogeneousLocalization.Away (projGrading F n) (X₀ F n)) (Localization.Away (X₀ F n))))

private theorem chartEvaluation_constants :
    (CommRingCat.ofHom (constants F n) ≫ CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom
      (projGrading F n) (Submonoid.powers (X₀ F n)))) ≫ chartEvaluation F n = 𝟙 _ := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change evalOne F n (algebraMap _ (Localization.Away (X₀ F n))
    (HomogeneousLocalization.fromZeroRingHom _ _ (constants F n r))) = r
  simp only [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.fromZeroRingHom,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, HomogeneousLocalization.val_mk]
  change evalOne F n (Localization.mk (MvPolynomial.C r) 1) = r
  rw [Localization.mk_one_eq_algebraMap, evalOne, IsLocalization.Away.lift_eq, MvPolynomial.eval_C]

/-- The projective point [1:…:1], defined on the first standard affine chart. -/
def standardPoint : Spec (.of F) ⟶ Proj (projGrading F n) :=
  Spec.map (chartEvaluation F n) ≫
  Proj.awayι _ (X₀ F n) (MvPolynomial.isHomogeneous_X _ _) Nat.zero_lt_one

theorem standardPoint_over : standardPoint F n ≫ projectiveStructure F n = 𝟙 _ := by
  rw [standardPoint, projectiveStructure, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, chartEvaluation_constants, Spec.map_id]

end ProjectivePoint

/-- A split projective fibre supplies a point over the original field-valued base point. -/
theorem lift_of_projective_fibre {B : Scheme.{u}} (p : B ⟶ Y) {F : Type u} [Field F]
    (y : Spec (.of F) ⟶ Y) (n : ℕ)
    (e : Over.mk (projectiveStructure F n) ≅ Over.mk (pullback.fst y p)) :
    ∃ t : Spec (.of F) ⟶ B, t ≫ p = y := by
  refine ⟨standardPoint F n ≫ e.hom.left ≫ pullback.snd y p, ?_⟩
  rw [Category.assoc, Category.assoc, ← pullback.condition (f := y) (g := p), ← Category.assoc e.hom.left,
    show e.hom.left ≫ pullback.fst y p = projectiveStructure F n from Over.w e.hom,
    ← Category.assoc, standardPoint_over, Category.id_comp]

end
end ConjectureEGeometry.AuxiliaryProduct
