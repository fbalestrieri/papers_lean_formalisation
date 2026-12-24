import Transfer.SymmetricMarked
import ConjectureE.SymmetricModels.CorrespondenceFibreSupport

/-! Movement into the configuration open and the reduced marked cycle. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
open ConjectureEGeometry.WeilEvaluation
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra MarkedCycleFibre.algebra
  MarkedCycleFibre.finite MarkedCycleFibre.closed ZeroCycle.finite_over_base

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  {X Y : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k} [IsProper p] [IsProper q]
open ConjectureEGeometry.AuxiliaryIncidence ConjectureEGeometry.CorrespondenceCycles
open ConjectureEGeometry.FlatCurvePullback
namespace Symmetric

variable {σ : Type} {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)}
  [IsClosedImmersion i] {m : ℕ} {l : Fin m} (M : MarkedResolution p i l)

local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "p₁" => structureMap L p
local notation "s₁" => structureMap L M.s
variable (v : Place L) [Algebra k v.FieldAt] [IsScalarTower k L v.FieldAt]

local notation "F" => v.FieldAt
local notation "e" => iteratedExtensionIso L F p

structure LocalData (M : MarkedResolution p i l) (v : Place L) [Algebra k v.FieldAt]
    (x : RationalPoint (Adelic.over (structureMap L M.s) v)) (n : ℕ+) where
  y : RationalPoint (Adelic.over (structureMap L M.s) v)
  u : space v.FieldAt ⟶ (globalConfiguration p (i := i) (Fin m)).toScheme
  comm : y.val ≫ ZeroCycle.projection v.FieldAt (structureMap L M.s) ≫ ZeroCycle.projection L M.s =
    u ≫ M.o
  Z : Finset (ClosedPoint (extended v.FieldAt p))
  marked : MarkedCycleFibre p (i := i) v.FieldAt m l u Z
  deg : degree (structureMap v.FieldAt p) (reduced Z) = m
  congr : ModN.mkQ n.val (RationalPoint.cls _ y) = ModN.mkQ n.val (RationalPoint.cls _ x)

omit [NumberField k] in
theorem move_local [Nonempty (W).toScheme] (t : Points (s₁)) (n : ℕ+) :
    Nonempty (LocalData M v (t v) n) := by
  let j := pullback.snd M.o (ZeroCycle.projection L M.s)
  haveI : Surjective (toBase k L) := ⟨Function.surjective_to_subsingleton _⟩
  haveI : Surjective (ZeroCycle.projection L M.s) :=
    inferInstanceAs (Surjective (pullback.fst M.s (toBase k L)))
  obtain ⟨a, _⟩ := (pullback.fst M.o (ZeroCycle.projection L M.s)).surjective
    (Classical.arbitrary (W).toScheme)
  letI : Nonempty (pullback M.o (ZeroCycle.projection L M.s) : Scheme) := ⟨a⟩
  have h : Variety (s₁) := ProjectiveSpace.variety_extension M.s M.variety (toBase k L)
  obtain ⟨y, b, hb, hy⟩ := Birational.move_open h j t n v
  let u := b ≫ pullback.fst M.o (ZeroCycle.projection L M.s)
  have hu : y.val ≫ ZeroCycle.projection F (s₁) ≫ ZeroCycle.projection L M.s = u ≫ M.o := by
    rw [← Category.assoc, hb]
    exact (Category.assoc ..).trans ((congrArg (b ≫ ·) pullback.condition.symm).trans
      (Category.assoc ..).symm)
  have hv : u ≫ configurationStructure p (i := i) (Fin m) = toBase k F := by
    rw [← M.ho, ← Category.assoc, ← hu]
    exact point_iteratedExtension v y
  obtain ⟨Z, hd, ⟨B⟩⟩ := configuration_support (p := p) (i := i) l u hv
  exact ⟨⟨y, u, hu, Z, B, hd, hy⟩⟩

namespace LocalData

variable {M v} {x : RationalPoint (Adelic.over (structureMap L M.s) v)} {N : ℕ+}
  (C : LocalData M v x N)

def cycle : ZeroCycle (localScheme (p₁) v) :=
  letI := LocallyOfFiniteType.jacobsonSpace (ConjectureEGeometry.ZeroCycles.extensionStructure F
    (ConjectureEGeometry.ZeroCycles.extensionStructure L p))
  push (e).inv (reduced C.Z)

omit [NumberField k] in
theorem push_cycle :
    letI := LocallyOfFiniteType.jacobsonSpace (ConjectureEGeometry.ZeroCycles.extensionStructure F p)
    push (e).hom C.cycle = reduced C.Z := by
  letI := LocallyOfFiniteType.jacobsonSpace (ConjectureEGeometry.ZeroCycles.extensionStructure F p)
  letI := LocallyOfFiniteType.jacobsonSpace (ConjectureEGeometry.ZeroCycles.extensionStructure F
    (ConjectureEGeometry.ZeroCycles.extensionStructure L p))
  unfold cycle
  rw [← push_comp, push_congr (Iso.inv_hom_id _), push_id]

def smaller {n : ℕ+} (h : n ∣ N) : LocalData M v x n :=
  { C with congr := congrArg (reduceMap (PNat.dvd_iff.mp h) (AddMonoidHom.id _)) C.congr }

end LocalData

omit [NumberField k] in
theorem moved_test (t : Points (s₁)) {N : ℕ+} (C : LocalData M v (t v) N) :
    ModN.mkQ N.val ((M.diagram.extend L).atPlace v (targets _ t v)) =
      ModN.mkQ N.val (localClass (p₁) v C.cycle) := by
  rw [point_congr M.diagram L v t C.y C.congr, marked_class M v C.y C.comm C.marked]
  rfl

end Symmetric
end
end ConjectureE.Transfer
