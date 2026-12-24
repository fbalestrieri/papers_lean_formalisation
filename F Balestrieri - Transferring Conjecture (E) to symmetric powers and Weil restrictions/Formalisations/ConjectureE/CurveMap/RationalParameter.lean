import ConjectureE.CurveMap.GenericParameter
import ConjectureE.CurveMap.CurveCompletion
import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-! # A parameter prescribed by a rational function

For a transcendental rational function f on a curve, t = f/(f−1)
defines a dominant map on a nonempty open, with f = t/(t−1).
-/

open CategoryTheory AlgebraicGeometry ConjectureEGeometry
open ConjectureEGeometry.PrincipalOrders ConjectureEGeometry.PrincipalDegree
open ConjectureEGeometry.ChowFiniteOrder
open scoped Polynomial
namespace ConjectureE.CurveMap
open Family
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]

theorem ratio_involution {F : Type u} [Field F] {f : F} (h : f ≠ 1) :
    f / (f - 1) / (f / (f - 1) - 1) = f := by
  have hs : f - 1 ≠ 0 := sub_ne_zero.mpr h
  have ht : f / (f - 1) - 1 = 1 / (f - 1) := by field_simp; ring
  rw [ht]
  field_simp

theorem transcendental_ratio {F : Type u} [Field F] [Algebra k F] {f : F}
    (h : Transcendental k f) : Transcendental k (f / (f - 1)) := by
  have hn : f ≠ 1 := fun e => h (e ▸ isAlgebraic_one)
  intro ha
  apply h
  rw [← ratio_involution hn, div_eq_mul_inv]
  exact ha.mul (ha.sub isAlgebraic_one).inv

variable (C : Curve.{u}) (p : C.scheme ⟶ Spec (.of k))

/-- The ground-field map used for algebraic constants agrees with the
one given by the generic point as a morphism of schemes. -/
theorem generic_base :
    Spec.map (CommRingCat.ofHom (baseToFunctionField C p)) = genericMorphism C.scheme ≫ p := by
  change Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫
    C.scheme.presheaf.germ ⊤ (genericPoint C.scheme) trivial) = _
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ,
    Category.assoc, Category.assoc, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- An affine-line point over the generic point encoding the inverse ratio. -/
theorem generic_parameter (f : C.scheme.functionFieldˣ)
    (hf : letI := (baseToFunctionField C p).toAlgebra; Transcendental k f.val) :
    ∃ a : Spec C.scheme.functionField ⟶ line k, IsDominant a ∧
      a ≫ lineBase k = genericMorphism C.scheme ≫ p ∧
      f.val = coordinate a / (coordinate a - 1) := by
  letI : Algebra k C.scheme.functionField := (baseToFunctionField C p).toAlgebra
  let t := f.val / (f.val - 1)
  let φ : k[X] →+* C.scheme.functionField := (Polynomial.aeval t).toRingHom
  have inj : Function.Injective φ := transcendental_iff_injective.mp (transcendental_ratio hf)
  refine ⟨Spec.map (CommRingCat.ofHom φ), spec_dominant inj, ?_, ?_⟩
  · rw [← generic_base C p, lineBase, ZeroCycle.toBase, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (Polynomial.aeval t).comp_algebraMap)
  · rw [coordinate, Spec.preimage_map]
    change f.val = Polynomial.aeval t Polynomial.X / (Polynomial.aeval t Polynomial.X - 1)
    rw [Polynomial.aeval_X]
    have hn : f.val ≠ 1 := fun e => hf (e ▸ isAlgebraic_one)
    exact (ratio_involution hn).symm

attribute [local instance] line_ft

/-- Spread a generic parameter out over a nonempty open subcurve. -/
theorem spread_parameter [LocallyOfFiniteType p] (a : Spec C.scheme.functionField ⟶ line k)
    [IsDominant a] (h : a ≫ lineBase k = genericMorphism C.scheme ≫ p) :
    ∃ (W : Curve.{u}) (i : W.scheme ⟶ C.scheme) (t : W.scheme ⟶ line k)
      (w : Spec C.scheme.functionField ⟶ W.scheme),
      IsOpenImmersion i ∧ IsDominant t ∧ t ≫ lineBase k = i ≫ p ∧
      w ≫ i = genericMorphism C.scheme ∧ w ≫ t = a := by
  let r := Scheme.PartialMap.ofFromSpecStalk p (lineBase k) a h
  have hx : genericPoint C.scheme ∈ r.domain :=
    Scheme.PartialMap.mem_domain_ofFromSpecStalk p (lineBase k) a h
  let w := r.domain.fromSpecStalkOfMem (genericPoint C.scheme) hx
  have hw : w ≫ r.hom = a :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk p (lineBase k) a h
  haveI : IsDominant (w ≫ r.hom) := by rw [hw]; infer_instance
  haveI : Nonempty r.domain.toScheme := ⟨⟨_,hx⟩⟩
  haveI := isIntegral_of_isOpenImmersion r.domain.ι
  haveI : IsNoetherian r.domain.toScheme :=
    { toIsLocallyNoetherian := isLocallyNoetherian_of_isOpenImmersion r.domain.ι
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace r.domain.ι }
  let W : Curve := ⟨r.domain.toScheme, (dim_open r.domain.ι p).trans C.dimension⟩
  exact ⟨W, r.domain.ι, r.hom, w, inferInstance, IsDominant.of_comp w r.hom,
    Scheme.PartialMap.ofFromSpecStalk_comp p (lineBase k) a h,
    r.domain.fromSpecStalkOfMem_ι _ hx, hw⟩

end
end ConjectureE.CurveMap
