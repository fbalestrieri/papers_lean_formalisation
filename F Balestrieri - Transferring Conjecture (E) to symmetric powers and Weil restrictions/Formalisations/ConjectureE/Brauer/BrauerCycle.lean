import ConjectureE.Core.ChowComparison
import ConjectureEGeometry.BrauerFieldTransfer

/-! # Evaluation of cohomological Brauer classes on zero-cycles

Use torsion in the second étale cohomology of the sheaf of units.
At a closed point, pull back to the residue field and apply the
cohomological corestriction given by the determinant norm.
-/

open CategoryTheory AlgebraicGeometry ConjectureEGeometry
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.BrauerFibreTrace
namespace ConjectureE.Brauer
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false

abbrev Br (X : Scheme.{u}) := EtaleBrauer.Brauer X
abbrev FieldBr (k : Type u) [Field k] := Br (Spec (.of k))

variable {X Y : Scheme.{u}} {k : Type u} [Field k]

theorem torsion (b : Br X) : IsOfFinAddOrder b := by
  obtain ⟨n,hn,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (show IsOfFinAddOrder b.val from b.property)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,Subtype.ext e⟩

abbrev Br₀ (p : X ⟶ Spec (.of k)) : AddSubgroup (Br X) := constantBrauerSubgroup (.of k) p

theorem mem_Br₀ (p : X ⟶ Spec (.of k)) (b : Br X) :
    b ∈ Br₀ p ↔ ∃ a : FieldBr k, brauerPullback p a = b := Iff.rfl

theorem constant_iff_surjective (p : X ⟶ Spec (.of k)) :
    Br₀ p = ⊤ ↔ Function.Surjective (brauerPullback p) := AddMonoidHom.range_eq_top

variable [CharZero k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]

def atClosedPoint (x : ClosedPoint X) : Br X →+ FieldBr k :=
  (fieldTransfer (residueMap p x.val) (residueMap_finite p x)).comp
    (brauerPullback (X.fromSpecResidueField x.val))

def eval : ZeroCycle X →+ (Br X →+ FieldBr k) :=
  FreeAbelianGroup.lift (atClosedPoint p)

@[simp] theorem eval_point (x : ClosedPoint X) :
    eval p (ZeroCycle.point x) = atClosedPoint p x := FreeAbelianGroup.lift_apply_of _ x

theorem point_constant (x : ClosedPoint X) (a : FieldBr k) :
    atClosedPoint p x (brauerPullback p a) = fieldDegree (residueMap p x.val) • a := by
  have e : Spec.map (CommRingCat.ofHom (residueMap p x.val)) =
      X.fromSpecResidueField x.val ≫ p := Spec.map_preimage _
  change fieldTransfer _ (residueMap_finite p x) (((brauerPullback (X.fromSpecResidueField x.val)).comp (brauerPullback p)) a) = _
  rw [← brauerPullback_comp, ← e]
  exact fieldTransfer_pullback (residueMap p x.val) (residueMap_finite p x) a

/-- A constant class evaluates by multiplication by degree, with the
integer signs of the cycle coefficients retained. -/
theorem eval_constant (z : ZeroCycle X) (a : FieldBr k) :
    eval p z (brauerPullback p a) = ZeroCycle.degree p z • a := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    change eval p (ZeroCycle.point x) _ = ZeroCycle.degree p (ZeroCycle.point x) • _
    rw [eval_point, point_constant, ZeroCycle.degree_point, Nat.cast_smul_eq_nsmul]
  | neg x hx => simp only [map_neg, AddMonoidHom.neg_apply, hx, neg_smul]
  | add z t hz ht => simp only [map_add, AddMonoidHom.add_apply, hz, ht, add_smul]

end
end ConjectureE.Brauer
