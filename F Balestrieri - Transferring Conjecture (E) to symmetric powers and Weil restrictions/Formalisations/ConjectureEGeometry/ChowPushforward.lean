import ConjectureEGeometry.ChowGroup

/-! # Testing rational equivalence and lifting field-valued points

A homomorphism on zero-cycles descends to the Chow group exactly when it kills
principal divisors on embedded curves. A point over a field extension gives a
rational point on the scalar extension whose projection recovers the original
point.
-/

open CategoryTheory AlgebraicGeometry
open ConjectureEGeometry.ZeroCycles ConjectureEGeometry.Chow
namespace ConjectureEGeometry.ChowPushforward

universe u v
noncomputable section

variable {X Y : Scheme.{u}} {K : Type u} [Field K]

/-- The precise condition for a homomorphism on cycles to descend to CH₀,
expressed only on individual principal divisors on embedded integral curves. -/
theorem kills_relations_iff {T : Type*} [AddCommGroup T] (F : ZeroCycles.Cycle X →+ T) :
    rationalEquivalence X ≤ F.ker ↔
    ∀ (C : EmbeddedCurve X) (h : C.curve.scheme.functionFieldˣ),
      F (pushforward C.inclusion (principalDivisor C.curve h)) = 0 := by
  rw [rationalEquivalence, AddSubgroup.closure_le]
  constructor
  · exact fun a C h => a ⟨C, h, rfl⟩
  · rintro a _ ⟨C, h, rfl⟩
    exact a C h

variable (q : X ⟶ Spec (.of K)) [LocallyOfFiniteType q]

variable (f : X ⟶ Y) [IsProper f] {T : Type v} [AddCommGroup T] (π : CH0 Y →+ T)

section ResiduePoints
open CategoryTheory.Limits

variable {L : Type u} [Field L] [Algebra K L]
variable (p : Y ⟶ Spec (.of K))

/-- View an L-valued point of Y over K as a rational point of Y_L over L. -/
def liftedPoint (s : Spec (.of L) ⟶ Y) (hs : s ≫ p = fieldExtensionMap L) :
    Spec (.of L) ⟶ scalarExtension L p :=
  pullback.lift s (𝟙 _) (by simpa using hs)

theorem liftedPoint_structure (s : Spec (.of L) ⟶ Y) (hs : s ≫ p = fieldExtensionMap L) :
    liftedPoint p s hs ≫ extensionStructure L p = 𝟙 _ := pullback.lift_snd _ _ _

theorem liftedPoint_projection (s : Spec (.of L) ⟶ Y) (hs : s ≫ p = fieldExtensionMap L) :
    liftedPoint p s hs ≫ extensionProjection L p = s := pullback.lift_fst _ _ _

variable [LocallyOfFiniteType p] [Module.Finite K L]

def liftedClosedPoint (s : Spec (.of L) ⟶ Y) (hs : s ≫ p = fieldExtensionMap L) :
    ClosedPoint (scalarExtension L p) :=
  rationalClosedPoint _ (liftedPoint p s hs) (liftedPoint_structure p s hs)

lemma image_liftedClosedPoint (s : Spec (.of L) ⟶ Y) (hs : s ≫ p = fieldExtensionMap L) :
    (imagePoint (extensionProjection L p) (liftedClosedPoint p s hs)).1 = s (IsLocalRing.closedPoint L) :=
  congrArg (fun t : Spec (.of L) ⟶ Y => t (IsLocalRing.closedPoint L)) (liftedPoint_projection p s hs)

lemma multiple_same_point (y : ClosedPoint Y) {a b : ℕ}
    (h : degree p (a • point y) = degree p (b • point y)) : a • point y = b • point y := by
  have hd : (pointDegree p y : ℤ) ≠ 0 := by exact_mod_cast (pointDegree_pos p y).ne'
  simp only [map_nsmul, degree_point, nsmul_eq_mul] at h
  have hab : a = b := by exact_mod_cast mul_right_cancel₀ hd h
  rw [hab]

end ResiduePoints

end
end ConjectureEGeometry.ChowPushforward
