import ConjectureE.Core.Modified

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

namespace ConjectureE

universe u

variable {K : Type u} [Field K] (L : Type u) [Field L] [Algebra K L]
  {X Y : Scheme.{u}} (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
  (f : X ⟶ Y) (hf : f ≫ q = p)

namespace ZeroCycle

/-- Scalar extension of a morphism over K. -/
def extendMap : extended L p ⟶ extended L q :=
  pullback.lift (projection L p ≫ f) (structureMap L p)
    (by rw [Category.assoc, hf]; exact pullback.condition)

theorem extendMap_fst :
    extendMap L p q f hf ≫ projection L q = projection L p ≫ f := pullback.lift_fst _ _ _

theorem extendMap_snd :
    extendMap L p q f hf ≫ structureMap L q = structureMap L p := pullback.lift_snd _ _ _

variable [LocallyOfFiniteType p] [LocallyOfFiniteType q]

omit [LocallyOfFiniteType q] in
theorem extendMap_ft : LocallyOfFiniteType (extendMap L p q f hf) := by
  haveI : LocallyOfFiniteType (extendMap L p q f hf ≫ structureMap L q) := by
    rw [extendMap_snd]
    infer_instance
  exact locallyOfFiniteType_of_comp _ (structureMap L q)

variable [Module.Finite K L] [LocallyOfFiniteType f]

theorem norm_push [JacobsonSpace Y] (z : ZeroCycle (extended L p)) :
    letI := LocallyOfFiniteType.jacobsonSpace (structureMap L q)
    letI := extendMap_ft L p q f hf
    norm L q (push (extendMap L p q f hf) z) = push f (norm L p z) := by
  letI := LocallyOfFiniteType.jacobsonSpace (structureMap L q)
  letI := extendMap_ft L p q f hf
  letI := projection_finite L p
  letI := projection_finite L q
  letI := LocallyOfFiniteType.jacobsonSpace p
  unfold norm
  rw [← push_comp, ← push_comp]
  congr 2
  exact extendMap_fst L p q f hf

end ZeroCycle

namespace CH0

variable [IsProper p] [IsProper q] [LocallyOfFiniteType f] [Module.Finite K L]

theorem push_norms : norms L p ≤ (norms L q).comap (push p q f hf) := by
  letI := LocallyOfFiniteType.jacobsonSpace q
  letI := LocallyOfFiniteType.jacobsonSpace (ZeroCycle.structureMap L q)
  letI := ZeroCycle.extendMap_ft L p q f hf
  rintro _ ⟨z, rfl⟩
  refine ⟨ZeroCycle.push (ZeroCycle.extendMap L p q f hf) z, ?_⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, push_mk, ZeroCycle.norm_push]

namespace ModNorm

/-- Pushforward on the quotient of the Chow group by norms. -/
def push : ModNorm L p →+ ModNorm L q :=
  QuotientAddGroup.map _ _ (CH0.push p q f hf) (push_norms L p q f hf)

end ModNorm
end CH0
end ConjectureE
