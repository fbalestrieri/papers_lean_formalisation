import Transfer.WeilRestrictions

/-! # Theorem 1.3 for any scheme representing Weil restriction -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveWeil
open ConjectureEGeometry.WeilEvaluation ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer
open SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {X Y Z T S : Scheme.{0}} {p : X ⟶ space K} {q : Y ⟶ space k} {r : Z ⟶ space k}
  {t : T ⟶ space k}

/-- The functorial definition of the Weil restriction. Here `OverHom`
means morphisms over the indicated field, and `extensionStructure K t`
is the structural morphism of the scalar extension of the test scheme. -/
structure Weil.Representation (p : X ⟶ space K) (q : Y ⟶ space k) where
  equiv {T : Scheme.{0}} (t : T ⟶ space k) :
    OverHom t q ≃ OverHom (extensionStructure K t) p
  natural {U T : Scheme.{0}} {u : U ⟶ space k} {t : T ⟶ space k}
    (a : OverHom u t) (x : OverHom t q) :
    equiv u (overComp a x) = overComp (extendOverHom K a) (equiv t x)

/-- A scheme over k represents the functor T ↦ Hom_K(T_K, X). -/
def IsWeilRestriction (p : X ⟶ space K) (q : Y ⟶ space k) : Prop :=
  Nonempty (Weil.Representation p q)

namespace Weil.Representation

/-- The projective model represents the Weil restriction functor. -/
def canonical [Infinite K] {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
    (p : X ⟶ space K) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K))
    [IsClosedImmersion i] : Representation p (structureMap b p (i := i)) where
  equiv t := pointsEquiv b p t
  natural a x := universalFamily_natural b p a x

variable (A : Representation p q) (B : Representation p r)

/-- The morphism corresponding to the universal element of A in B. -/
def compare : OverHom q r :=
  (B.equiv q).symm (A.equiv q ⟨𝟙 _,Category.id_comp _⟩)

theorem compare_natural (x : OverHom t q) :
    B.equiv t (overComp x (A.compare B)) = A.equiv t x := by
  rw [B.natural,compare,Equiv.apply_symm_apply,← A.natural]
  exact congrArg (A.equiv t) (Subtype.ext (Category.comp_id _))

theorem compare_inv : (A.compare B).val ≫ (B.compare A).val = 𝟙 _ := by
  suffices overComp (A.compare B) (B.compare A) = (⟨𝟙 _,Category.id_comp _⟩ : OverHom q q)
      from congrArg Subtype.val this
  apply (A.equiv q).injective
  rw [B.compare_natural,compare,Equiv.apply_symm_apply]

/-- Uniqueness up to the canonical isomorphism over k. -/
def iso : Y ≅ Z where
  hom := (A.compare B).val
  inv := (B.compare A).val
  hom_inv_id := A.compare_inv B
  inv_hom_id := B.compare_inv A

theorem iso_over : (A.iso B).hom ≫ r = q := (A.compare B).property

end Weil.Representation

theorem IsWeilRestriction.iso (h : IsWeilRestriction p q) (h' : IsWeilRestriction p r) :
    ∃ e : Y ≅ Z, e.hom ≫ r = q := by
  obtain ⟨A⟩ := h
  obtain ⟨B⟩ := h'
  exact ⟨A.iso B,A.iso_over B⟩

omit [Algebra k K] in
theorem variety_of_iso (e : Y ≅ Z) (he : e.hom ≫ r = q) (hr : Variety r) : Variety q := by
  have sq : IsPullback e.hom q r (𝟙 (space k)) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  refine ⟨MorphismProperty.of_isPullback sq hr.smooth,?_,
    MorphismProperty.of_isPullback sq hr.geometricallyIntegral⟩
  obtain ⟨d,j,hj,h⟩ := hr.projective
  exact ⟨d,e.hom ≫ j,inferInstance,by rw [Category.assoc,h,he]⟩

variable [NumberField k] [NumberField K] [Module.Finite k K]

theorem exists_weil_restriction (k : Type) [Field k] [NumberField k] [Algebra k K]
    [Module.Finite k K] (hp : Variety p) :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ space k), IsWeilRestriction p q := by
  obtain ⟨d,i,hi,-⟩ := hp.projective
  exact ⟨_,_,⟨Weil.Representation.canonical (Module.finBasis k K) p i⟩⟩

/-- Smoothness, projectivity and geometric integrality follow from the
universal property and the corresponding facts for the explicit scheme. -/
theorem IsWeilRestriction.variety (h : IsWeilRestriction p q) (hp : Variety p) : Variety q := by
  obtain ⟨d,i,hi,-⟩ := hp.projective
  let b := Module.finBasis k K
  have hw : IsWeilRestriction p (structureMap b p (i := i)) :=
    ⟨Weil.Representation.canonical b p i⟩
  obtain ⟨e,he⟩ := h.iso hw
  exact variety_of_iso e he (weil_variety (k := k) p hp i)

omit [NumberField K] [Algebra k K] [Module.Finite k K] in
/-- The same argument applies to any smooth projective birational model
once the finiteness hypothesis is known on the source. -/
theorem CommonOpen.exact_after [IsProper q] [IsProper r] (C : CommonOpen q r)
    (hq : Variety q) (hr : Variety r) (hE : ExactAfter q) (fin : FiniteOverExtensions q) :
    ExactAfter r := by
  have fin' := Birational.finite_of_common_open hq fin hr C
  exact exact_after_of_primary_approximation r hr fin'
    (Birational.transfer hq hr fin' C (Birational.approximation_of_exact hq hE fin))

/-- Theorem 1.3 for every representing scheme of the Weil restriction.
No choice of coordinates or basis occurs in this statement. -/
theorem theorem_1_3_representing (hp : Variety p)
    (hE : letI := hp.proper p; ExactAfter p) (fin : FiniteOverExtensions p)
    (h : IsWeilRestriction p q) :
    letI := (h.variety hp).proper q
    ExactAfter q := by
  haveI := hp.proper p
  haveI := (h.variety hp).proper q
  obtain ⟨d,i,hi,hi'⟩ := hp.projective
  let b := Module.finBasis k K
  let w := structureMap b p (i := i)
  have hw : IsWeilRestriction p w := ⟨Weil.Representation.canonical b p i⟩
  have hv : Variety w := weil_variety (k := k) p hp i
  haveI := hv.proper w
  obtain ⟨e,he⟩ := hw.iso h
  have C : CommonOpen w q :=
    ⟨_,hv.nonempty w,𝟙 _,e.hom,inferInstance,inferInstance,(Category.id_comp _).trans he.symm⟩
  exact C.exact_after hv (h.variety hp) (theorem_1_3 k p hp hE fin d i hi')
    (Weil.finite_after b p i hp fin)

end
end ConjectureE.Transfer
