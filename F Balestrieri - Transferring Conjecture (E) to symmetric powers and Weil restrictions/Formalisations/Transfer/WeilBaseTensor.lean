import Transfer.WeilFactorPoints

/-!
# The tensor decomposition on all parameter schemes

A decomposition of L ⊗[k] K into fields F i gives a coproduct decomposition
of T ×ₖ K into the T ×ₗ F i for every L-scheme T. This also applies to
nonreduced test schemes.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ProjectiveWeil ConjectureEGeometry.WeilAffine
open ConjectureEGeometry.ZeroCycles
open scoped TensorProduct
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 85000

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {I : Type} {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra L (F i)] [∀ i, Algebra K (F i)]

/-- A field decomposition with specified maps from both coefficients. -/
structure TensorFactors (k K L : Type) [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] (F : I → Type)
    [∀ i, Field (F i)] [∀ i, Algebra L (F i)] [∀ i, Algebra K (F i)] where
  equiv : L ⊗[k] K ≃ₐ[L] (∀ i, F i)
  right : ∀ (i : I) (x : K), equiv (1 ⊗ₜ[k] x) i = algebraMap K (F i) x

namespace TensorFactors

attribute [local instance] rightFactor

/-- The canonical decomposition indexed by maximal ideals. -/
def canonical (k K L : Type) [Field k] [CharZero k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Module.Finite k K] :
    TensorFactors k K L (Localization.FactorField k L K) where
  equiv := Localization.tensorEquiv k L K
  right _ _ := rfl

variable (A : TensorFactors k K L F)

def switched : K ⊗[k] L ≃+* (∀ i, F i) :=
  (Algebra.TensorProduct.comm k K L).toRingEquiv.trans A.equiv.toRingEquiv

def inclusion (i : I) : Spec (.of (F i)) ⟶ Spec (.of (K ⊗[k] L)) :=
  Spec.map (CommRingCat.ofHom ((Pi.evalRingHom _ i).comp A.switched.toRingHom))

def summand (i : I) : Spec (.of (F i)) ⟶ scalarExtension K (scalarMap (k := k) L) :=
  A.inclusion i ≫ (tensorSchemeIso (k := k) (K := K) L).hom

@[reassoc]
theorem summand_fst (i : I) :
    A.summand i ≫ extensionProjection K _ = scalarMap (k := L) (F i) := by
  change (_ ≫ _) ≫ pullback.fst _ _ = _
  rw [Category.assoc,tensorSchemeIso_fst,inclusion,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => congrFun (A.equiv.commutes x) i

@[reassoc]
theorem summand_snd (i : I) :
    A.summand i ≫ extensionStructure K _ = scalarMap (k := K) (F i) := by
  change (_ ≫ _) ≫ pullback.snd _ _ = _
  rw [Category.assoc,tensorSchemeIso_snd,inclusion,scalarMap,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => A.right i x

include A in
theorem over_base (i : I) :
    scalarMap (k := L) (F i) ≫ scalarMap (k := k) L =
      scalarMap (k := K) (F i) ≫ scalarMap (k := k) K := by
  rw [← A.summand_fst i,← A.summand_snd i,Category.assoc,Category.assoc]
  exact congrArg (A.summand i ≫ ·) pullback.condition

def coefficientCofan : Cofan (fun i => Spec (.of (F i))) :=
  Cofan.mk _ A.summand

def coefficientColimit [Finite I] : IsColimit A.coefficientCofan := by
  apply Nonempty.some
  apply (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).mpr
  let f := CommRingCat.ofHom A.switched.toRingHom
  haveI : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr A.switched.bijective
  have h : Sigma.desc A.summand = sigmaSpec (fun i => CommRingCat.of (F i)) ≫
      Spec.map f ≫ (tensorSchemeIso (k := k) (K := K) L).hom := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_desc,ι_sigmaSpec_assoc,← Spec.map_comp_assoc]
    rfl
  change IsIso (Sigma.desc A.summand)
  rw [h]
  infer_instance

variable {T : Scheme.{0}} (t : T ⟶ Spec (.of L))

/-- The maps from the individual tensor components of a test scheme. -/
def part (i : I) : scalarExtension (F i) t ⟶ scalarExtension K (t ≫ scalarMap (k := k) L) :=
  pullback.lift (extensionProjection (F i) t)
    (extensionStructure (F i) t ≫ scalarMap (k := K) (F i)) (by
      erw [Category.assoc,← A.over_base,← Category.assoc,← Category.assoc]
      exact congrArg (· ≫ scalarMap (k := k) L) pullback.condition)

@[reassoc]
theorem part_fst (i : I) :
    A.part t i ≫ extensionProjection K _ = extensionProjection (F i) t :=
  pullback.lift_fst ..

@[reassoc]
theorem part_snd (i : I) :
    A.part t i ≫ extensionStructure K _ =
      extensionStructure (F i) t ≫ scalarMap (k := K) (F i) :=
  pullback.lift_snd ..

theorem part_square (i : I) :
    A.part t i ≫ LocalBaseChange.map K t (scalarMap (k := k) L) =
      extensionStructure (F i) t ≫ A.summand i := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ extensionProjection K _ = (_ ≫ _) ≫ extensionProjection K _
    rw [Category.assoc,LocalBaseChange.map_projection,part_fst_assoc,
      Category.assoc,summand_fst]
    exact pullback.condition
  · change (_ ≫ _) ≫ extensionStructure K _ = (_ ≫ _) ≫ extensionStructure K _
    rw [Category.assoc,LocalBaseChange.map_structure,part_snd,Category.assoc,summand_snd]

def cofan : Cofan (fun i => scalarExtension (F i) t) := Cofan.mk _ (A.part t)

/-- The tensor decomposition is stable under every base change T → Spec L. -/
def colimit [Finite I] : IsColimit (A.cofan t) := by
  let h := FinitaryPreExtensive.isUniversal_finiteCoproducts A.coefficientColimit
  exact (h.nonempty_isColimit_of_isPullback_left (fun i => scalarMap (k := L) (F i))
    (extensionProjection K _) t
    (fun i => extensionProjection (F i) t) (fun i => extensionStructure (F i) t)
    (fun i => IsPullback.of_hasPullback t (scalarMap (k := L) (F i)))
    (LocalBaseChange.isPullback_map K t (scalarMap (k := k) L)).flip
    (A.cofan t) (Iso.refl _) A.summand_fst
    (fun i => by simpa only [Iso.refl_hom, Category.id_comp] using A.part_fst t i)
    (fun i => by simpa only [Iso.refl_hom, Category.id_comp] using A.part_square t i)).some

end TensorFactors
end ConjectureE.Transfer.Weil
