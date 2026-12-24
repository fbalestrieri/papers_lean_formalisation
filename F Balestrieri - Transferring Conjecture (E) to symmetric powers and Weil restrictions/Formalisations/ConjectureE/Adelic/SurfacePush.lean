import ConjectureE.Core.Places

/-!
# Proper pushforward on the modified local Chow groups

After scalar extension, ordinary pushforward induces the map on the
quotient by norms at real places. The resulting local maps commute
with projection to the modified groups.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureE.ZeroCycle
noncomputable section

namespace ConjectureE.Adelic

variable {K : Type} [Field K] [NumberField K]
  {X Y S : Scheme.{0}} (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsProper p] [IsProper q]
  (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ q = p)

/-- Proper pushforward on the unmodified groups after extending scalars. -/
def fullPush (v : Place K) : CH0 (over p v) →+ CH0 (over q v) :=
  letI := extendMap_ft v.FieldAt p q f hf
  CH0.push _ _ (extendMap v.FieldAt p q f hf) (extendMap_snd v.FieldAt p q f hf)

def localPush : ∀ v, Local p v →+ Local q v
  | .finite u => fullPush p q f hf (.finite u)
  | .real u h =>
    let v := Place.real u h
    letI : Algebra K ℝ := Place.algebraAt v
    letI := extendMap_ft v.FieldAt p q f hf
    CH0.ModNorm.push ℂ (over p v) (over q v) (extendMap v.FieldAt p q f hf)
      (extendMap_snd v.FieldAt p q f hf)
  | .complex _ _ => 0

omit [LocallyOfFiniteType f] in
theorem localPush_quotient (v : Place K) (z : CH0 (over p v)) :
    localPush p q f hf v (quotient p v z) = quotient q v (fullPush p q f hf v z) := by
  cases v with
  | finite | real => rfl
  | complex => rfl

end ConjectureE.Adelic
