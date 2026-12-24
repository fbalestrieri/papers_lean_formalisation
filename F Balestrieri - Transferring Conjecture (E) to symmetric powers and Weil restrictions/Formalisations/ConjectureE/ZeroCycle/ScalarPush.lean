import ConjectureE.Core.IntegralFamily

/-!
# Scalar extension of cycles under a map from a family

A family over the affine line need not be proper over its ground field.
To compare its pushforward with localisation, factor each closed point
through its residue field. Both maps from that field are proper.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

namespace ConjectureE.ZeroCycle
universe u

variable {K : Type u} [Field K] (L : Type u) [Field L] [Algebra K L]
    {X Y Z : Scheme.{u}} (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) (r : Z ⟶ Spec (.of K))

theorem extendMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f ≫ q = p) (hg : g ≫ r = q) :
    extendMap L p q f hf ≫ extendMap L q r g hg =
      extendMap L p r (f ≫ g) (by rw [Category.assoc, hg, hf]) := by
  apply pullback.hom_ext
  · change _ ≫ projection L r = _ ≫ projection L r
    rw [Category.assoc, extendMap_fst, ← Category.assoc, extendMap_fst,
      Category.assoc, extendMap_fst]
  · change _ ≫ structureMap L r = _ ≫ structureMap L r
    rw [Category.assoc, extendMap_snd, extendMap_snd, extendMap_snd]

theorem extendMap_square (f : X ⟶ Y) (hf : f ≫ q = p) :
    IsPullback (extendMap L p q f hf) (projection L p) (projection L q) f := by
  refine IsPullback.of_right (h₁₂ := structureMap L q) (h₂₂ := q) ?_
    (extendMap_fst L p q f hf) (IsPullback.of_hasPullback q (toBase K L)).flip
  rw [extendMap_snd, hf]
  exact (IsPullback.of_hasPullback p (toBase K L)).flip

variable [CharZero K] [LocallyOfFiniteType p] [LocallyOfFiniteType q] [IsSeparated q]

theorem baseChange_push_ft (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ q = p)
    (z : ZeroCycle X) :
    letI := LocallyOfFiniteType.jacobsonSpace q
    letI := LocallyOfFiniteType.jacobsonSpace (structureMap L q)
    letI := extendMap_ft L p q f hf
    baseChange L q (push f z) = push (extendMap L p q f hf) (baseChange L p z) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := LocallyOfFiniteType.jacobsonSpace q
  letI := LocallyOfFiniteType.jacobsonSpace (structureMap L p)
  letI := LocallyOfFiniteType.jacobsonSpace (structureMap L q)
  letI := extendMap_ft L p q f hf
  suffices (baseChange L q).comp (push f) =
      (push (extendMap L p q f hf)).comp (baseChange L p) from DFunLike.congr_fun this z
  apply FreeAbelianGroup.lift_ext
  intro x
  let D := X.residueField x.val
  let i := X.fromSpecResidueField x.val
  haveI : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp x.property
  let s := i ≫ p
  haveI : IsFinite s :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have his : (i ≫ f) ≫ q = s := by rw [Category.assoc, hf]
  haveI : IsFinite ((i ≫ f) ≫ q) := his.symm ▸ inferInstanceAs (IsFinite s)
  haveI := IsFinite.of_comp (i ≫ f) q
  letI := extendMap_ft L s p i rfl
  letI := extendMap_ft L s q (i ≫ f) his
  have hi : push i (point (specPoint D)) = point x := of_residue_point p x
  change baseChange L q (push f (point x)) = push _ (baseChange L p (point x))
  rw [← hi, ← push_comp, baseChange_push L s q (i ≫ f) his,
    baseChange_push L s p i rfl, ← push_comp,
    push_congr (extendMap_comp L s p q i f rfl hf)]

end ConjectureE.ZeroCycle
