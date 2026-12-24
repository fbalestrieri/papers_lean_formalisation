import ConjectureE.CurveMap.BoundaryValuation
import ConjectureE.CurveMap.FiniteNormalization
import ConjectureE.Family.LineDivisor
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import ConjectureEGeometry.AlgebraicConstants

/-! # The parameter at boundary points of a finite cover of the line

A valuation centered outside the cover cannot contain the affine coordinate.
Otherwise the valuative criterion of properness would put its center inside
the cover. The resulting order formula also applies to a singular completion.
-/

open CategoryTheory AlgebraicGeometry ConjectureEGeometry
open ConjectureEGeometry.ChowFiniteOrder ConjectureEGeometry.PrincipalOrders
open scoped Polynomial
namespace ConjectureE.CurveMap
open Family
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false

variable {k F : Type u} [Field k] [Field F]

/-- The value of the affine coordinate at a field-valued point. -/
def coordinate (w : Spec (.of F) ⟶ line k) : F := (Spec.preimage w).hom Polynomial.X

theorem spec_dominant {A B : Type u} [CommRing A] [CommRing B]
    {φ : A →+* B} (h : Function.Injective φ) : IsDominant (Spec.map (CommRingCat.ofHom φ)) := by
  constructor
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).mpr
  rw [(RingHom.injective_iff_ker_eq_bot _).mp h]
  exact bot_le

/-- If the parameter lies in a valuation ring, the corresponding generic
point on the line extends over that ring. -/
theorem extend_line (V : ValuationSubring F) (w : Spec (.of F) ⟶ line k)
    (s : Spec (.of V) ⟶ Spec (.of k))
    (over : w ≫ lineBase k = Spec.map (CommRingCat.ofHom (algebraMap V F)) ≫ s)
    (ht : coordinate w ∈ V) :
    ∃ l : Spec (.of V) ⟶ line k,
      w = Spec.map (CommRingCat.ofHom (algebraMap V F)) ≫ l := by
  let c := (Spec.preimage s).hom
  let t : V := ⟨coordinate w, ht⟩
  let φ : k[X] →+* V := Polynomial.eval₂RingHom c t
  refine ⟨Spec.map (CommRingCat.ofHom φ), ?_⟩
  rw [← Spec.map_comp, ← Spec.map_preimage w]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    have hc := congrArg Spec.preimage over
    unfold lineBase ZeroCycle.toBase at hc
    rw [Spec.preimage_comp, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at hc
    change (Spec.preimage w).hom (Polynomial.C a) =
      algebraMap V F (Polynomial.eval₂ c t (Polynomial.C a))
    rw [Polynomial.eval₂_C]
    exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp hc) a
  · change coordinate w = algebraMap V F (Polynomial.eval₂ c t Polynomial.X)
    rw [Polynomial.eval₂_X]
    rfl

/-- Properness supplies the lift to the finite cover. -/
theorem lift_valuation {U Y : Scheme.{u}} (q : U ⟶ Y) [IsProper q]
    (V : ValuationSubring F) (w : Spec (.of F) ⟶ U) (l : Spec (.of V) ⟶ Y)
    (h : w ≫ q = Spec.map (CommRingCat.ofHom (algebraMap V F)) ≫ l) :
    ∃ z : Spec (.of V) ⟶ U, Spec.map (CommRingCat.ofHom (algebraMap V F)) ≫ z = w := by
  let sq : ValuativeCommSq q := {
    R := V
    K := F
    i₁ := w
    i₂ := l
    commSq := ⟨h⟩ }
  have closed : UniversallyClosed q := inferInstance
  change (@UniversallyClosed) q at closed
  rw [UniversallyClosed.eq_valuativeCriterion] at closed
  have ex : ValuativeCriterion.Existence q := closed.1
  obtain ⟨z,hz,_⟩ := (ex sq).exists_lift
  exact ⟨z,hz⟩

variable {D : Curve.{u}} {U : Scheme.{u}} (p : D.scheme ⟶ Spec (.of k)) [IsSeparated p]
  (j : U ⟶ D.scheme) (q : U ⟶ line k) [IsProper q] (over : j ≫ p = q ≫ lineBase k)
  (w : Spec D.scheme.functionField ⟶ U) (hw : w ≫ j = genericMorphism D.scheme)

include over hw in
theorem parameter_pole (y : D.scheme) (hy : y ∉ Set.range j)
    (V : ValuationSubring D.scheme.functionField) (i : D.scheme.presheaf.stalk y →+* V)
    (hi : ∀ a, (i a : D.scheme.functionField) = algebraMap _ D.scheme.functionField a)
    [IsLocalHom i] : coordinate (w ≫ q) ∉ V := by
  let L := D.scheme.functionField
  let ι := Spec.map (CommRingCat.ofHom (algebraMap V L))
  let v := Spec.map (CommRingCat.ofHom i) ≫ D.scheme.fromSpecStalk y
  have iv : ι ≫ v = genericMorphism D.scheme := by
    dsimp only [ι,v]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have eq : (algebraMap V L).comp i = algebraMap _ L := RingHom.ext hi
    rw [eq]
    exact D.scheme.SpecMap_stalkSpecializes_fromSpecStalk
      ((genericPoint_spec D.scheme).specializes trivial)
  have hc : (w ≫ q) ≫ lineBase k = ι ≫ v ≫ p := by
    rw [Category.assoc, ← over, ← Category.assoc, hw, ← iv, Category.assoc]
  intro ht
  obtain ⟨l,hl⟩ := extend_line V (w ≫ q) (v ≫ p) hc ht
  obtain ⟨z,hz⟩ := lift_valuation q V w l hl
  haveI : D.scheme.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from p]
    infer_instance
  haveI : IsDominant ι := spec_dominant (IsFractionRing.injective V L)
  have eq : z ≫ j = v := by
    apply ext_of_isDominant ι
    rw [← Category.assoc, show ι ≫ z = w from hz, hw, iv]
  apply hy
  refine ⟨z (IsLocalRing.closedPoint V), ?_⟩
  rw [← Scheme.Hom.comp_apply, eq]
  change D.scheme.fromSpecStalk y
    ((Spec.map (CommRingCat.ofHom i)) (IsLocalRing.closedPoint V)) = y
  rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

include over hw in
/-- No missing point contributes to the divisor of the ratio. -/
theorem order_boundary (y : D.scheme) (hy : y ∉ Set.range j)
    (r : D.scheme.functionFieldˣ)
    (hr : r.val = coordinate (w ≫ q) / (coordinate (w ≫ q) - 1)) :
    order D y r = 0 := by
  apply PrincipalDegree.order_zero_of_integral_unit r.ne_zero
  · apply integral_of_local_test
    intro V i hi hl
    rw [hr]
    exact (ratio_at_pole V (parameter_pole p j q over w hw y hy V i hi)).1
  · apply integral_of_local_test
    intro V i hi hl
    rw [hr]
    exact (ratio_at_pole V (parameter_pole p j q over w hw y hy V i hi)).2

end
end ConjectureE.CurveMap
