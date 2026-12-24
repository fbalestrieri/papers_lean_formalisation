import Transfer.WeilProduct

/-!
# Multiplicities at points over arbitrary field extensions

A point over a transcendental extension may have nonclosed image. We assign
such an image multiplicity zero. At a closed image in characteristic zero,
separability of the residue field preserves the coefficient under base change.
-/

open AlgebraicGeometry CategoryTheory
open FreeAbelianGroup (coeff)
open ConjectureEGeometry.PrincipalBaseChange
open scoped Classical
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] {X : Scheme.{0}}

/-- Multiplicity evaluated at an arbitrary scheme point. -/
def multiplicity (z : ZeroCycle X) (x : X) : ℤ :=
  if h : IsClosed {x} then coeff ⟨x,h⟩ z else 0

/-- Multiplicity seen by a field-valued point. -/
def value (z : ZeroCycle X) (x : Spec (.of Ω) ⟶ X) : ℤ :=
  multiplicity z (x (IsLocalRing.closedPoint Ω))

theorem value_comp (z : ZeroCycle X) (x : Spec (.of L) ⟶ X) (i : Spec (.of Ω) ⟶ Spec (.of L)) :
    value z (i ≫ x) = value z x :=
  congrArg (fun u => multiplicity z (x u)) (Subsingleton.elim _ _)

theorem multiplicity_closed (z : ZeroCycle X) (x : ClosedPoint X) :
    multiplicity z x.val = coeff x z := by
  rw [multiplicity,dif_pos (show IsClosed {x.val} from x.property)]

variable (p : X ⟶ Spec (.of K))

theorem value_closed [IsSeparated p] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (z : ZeroCycle X) (x : Points p Ω) :
    value z x.val = coeff (closed p x) z :=
  multiplicity_closed z (closed p x)

theorem coeff_baseChange [CharZero K] [Algebra K L] [LocallyOfFiniteType p]
    (z : ZeroCycle X) (y : ClosedPoint (ZeroCycle.extended L p)) :
    coeff y (ZeroCycle.baseChange L p z) = multiplicity z (ZeroCycle.projection L p y.val) := by
  rw [ZeroCycle.baseChange_eq_localize,multiplicity]
  split
  · exact coeff_localize L p y _ rfl z
  · next h => exact coeff_localize_nonclosed L p y h z

theorem value_baseChange [CharZero K] [Algebra K L] [LocallyOfFiniteType p] [IsSeparated p]
    [Algebra L Ω] [Algebra.IsAlgebraic L Ω] (z : ZeroCycle X)
    (y : Points (ZeroCycle.structureMap L p) Ω) :
    value (ZeroCycle.baseChange L p z) y.val =
      value z (y.val ≫ ZeroCycle.projection L p) := by
  rw [value_closed _ _ y,coeff_baseChange]
  rfl

variable (L) [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]

/-- Pull a point up to a larger field without changing its underlying cycle weight. -/
def extend (x : Points p L) : Points p Ω :=
  ⟨ZeroCycle.toBase L Ω ≫ x.val,by
    rw [Category.assoc,x.property,ZeroCycle.toBase,ZeroCycle.toBase,ZeroCycle.toBase,
      ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K L Ω).symm)⟩

/-- A point with closed image factors through any algebraically closed
intermediate field, even when Ω is transcendental over the base field. -/
theorem lift_closed [IsAlgClosed L] [LocallyOfFiniteType p] (x : Points p Ω)
    (hx : IsClosed {x.val (IsLocalRing.closedPoint Ω)}) :
    ∃ y : Points p L, extend (Ω := Ω) L p y = x := by
  let v : ClosedPoint X := ⟨_,hx⟩
  letI : Algebra K (X.residueField v.val) := (residueMap p v.val).toAlgebra
  haveI : Module.Finite K (X.residueField v.val) := residueMap_finite p v
  let r := X.descResidueField (Scheme.stalkClosedPointTo x.val)
  have h : Spec.map r ≫ X.fromSpecResidueField v.val = x.val :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω X x.val
  have e : Spec.preimage (X.fromSpecResidueField v.val ≫ p) ≫ r =
      CommRingCat.ofHom (algebraMap K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,← Category.assoc,h]
    exact x.property
  let i : X.residueField v.val →ₐ[K] Ω :=
    { r.hom with commutes' := fun t => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) t }
  let E : (X.residueField v.val →ₐ[K] L) ≃ (X.residueField v.val →ₐ[K] Ω) :=
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits Ω L (fun _ => IsAlgClosed.splits _)
  obtain ⟨j,hj⟩ := E.surjective i
  refine ⟨⟨Spec.map (CommRingCat.ofHom j.toRingHom) ≫ X.fromSpecResidueField v.val,?_⟩,?_⟩
  · rw [Category.assoc,ZeroCycle.residue_over_base p v,ZeroCycle.toBase,ZeroCycle.toBase,
      ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext j.comp_algebraMap)
  · apply Subtype.ext
    change ZeroCycle.toBase L Ω ≫ Spec.map (CommRingCat.ofHom j.toRingHom) ≫
      X.fromSpecResidueField v.val = x.val
    rw [← Category.assoc,ZeroCycle.toBase,← Spec.map_comp]
    exact (congrArg (fun f => Spec.map f ≫ X.fromSpecResidueField v.val)
      (CommRingCat.hom_ext (congrArg AlgHom.toRingHom hj))).trans h

end ConjectureE.Transfer.Weil
