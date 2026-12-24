import Transfer.WeilBaseTensor
import Transfer.ExteriorProduct

/-!
# Weil restriction commutes with extension of the base field

For arbitrary L/k the scalar extension of the representing scheme is
the product of the Weil restrictions for the field factors of L ⊗[k] K.
The representation and its naturality are proved for every test scheme.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ProjectiveWeil ConjectureEGeometry.WeilAffine
open ConjectureEGeometry.WeilEvaluation ConjectureEGeometry.ZeroCycles
noncomputable section

namespace ConjectureE.Transfer.Weil.TensorFactors

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 3500
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {I : Type} {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra L (F i)] [∀ i, Algebra K (F i)]
  (A : TensorFactors k K L F)
  {T S : Scheme.{0}} (t : T ⟶ Spec (.of L)) {s : S ⟶ Spec (.of L)}

def below (x : OverHom s t) :
    OverHom (s ≫ scalarMap (k := k) L) (t ≫ scalarMap (k := k) L) :=
  ⟨x.val,by rw [← Category.assoc,x.property]⟩

@[reassoc]
theorem part_natural (x : OverHom s t) (i : I) :
    A.part s i ≫ (extendOverHom K (below (k := k) t x)).val =
      (extendOverHom (F i) x).val ≫ A.part t i := by
  apply pullback.hom_ext
  · change (_ ≫ relativeMap K _ _ _) ≫ extensionProjection K _ =
      (relativeMap (F i) _ _ _ ≫ _) ≫ extensionProjection K _
    rw [Category.assoc,relativeMap_projection,part_fst_assoc,Category.assoc,
      part_fst,relativeMap_projection]
    rfl
  · change (_ ≫ relativeMap K _ _ _) ≫ extensionStructure K _ =
      (relativeMap (F i) _ _ _ ≫ _) ≫ extensionStructure K _
    rw [Category.assoc,relativeMap_structure,part_snd,Category.assoc,part_snd,
      relativeMap_structure_assoc]

variable [Finite I]
section
variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K))

/-- The family on each tensor component before applying adjunction. -/
def restrictFamily :
    OverHom (extensionStructure K (t ≫ scalarMap (k := k) L)) p ≃
      ∀ i, OverHom (extensionStructure (F i) t ≫ scalarMap (k := K) (F i)) p where
  toFun x i := ⟨A.part t i ≫ x.val,by rw [Category.assoc,x.property,part_snd]⟩
  invFun x := ⟨Cofan.IsColimit.desc (A.colimit t) (fun i => (x i).val),by
    apply Cofan.IsColimit.hom_ext (A.colimit t)
    intro i
    rw [Cofan.IsColimit.fac_assoc,(x i).property]
    exact (A.part_snd t i).symm⟩
  left_inv x := Subtype.ext (Cofan.IsColimit.hom_ext (A.colimit t) _ _ fun i =>
    Cofan.IsColimit.fac (A.colimit t) _ i)
  right_inv x := funext fun i => Subtype.ext
    (Cofan.IsColimit.fac (A.colimit t) (fun j => (x j).val) i)
end

variable [CharZero K] [∀ i, CharZero (F i)]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]
  {υ τ : I → Type} [∀ i, Fintype (υ i)] [∀ i, DecidableEq (υ i)]
  (c : ∀ i, Module.Basis (υ i) L (F i))
  (u : ∀ i, ZeroCycle.extended (F i) p ⟶ Proj (MvPolynomial.homogeneousSubmodule (τ i) (F i)))
  [∀ i, IsClosedImmersion (u i)]

local notation "W" => structureMap b p (i := j)
local notation "W'" => ZeroCycle.structureMap L W
local notation "P" => fun i : I => ZeroCycle.structureMap (F i) p

/-- The family of representing schemes over L. -/
abbrev factorMap (i : I) := structureMap (c i) ((P) i) (i := u i)

local notation "V" => factorMap p c u

/-- Adjunction, decomposition of the parameter, then the adjunctions for
the individual extensions F i / L. -/
def productEquiv : OverHom t W' ≃ ∀ i, OverHom t (V i) :=
  (basePoints W (scalarMap (k := k) L) t).trans <|
    (pointsEquiv b p _).trans <| (A.restrictFamily t p).trans <|
      Equiv.piCongrRight fun i =>
        (basePoints p (scalarMap (k := K) (F i)) (extensionStructure (F i) t)).symm.trans
          (pointsEquiv (c i) ((P) i) (i := u i) t).symm

theorem productEquiv_eval (x : OverHom t W') (i : I) :
    (universalFamily (c i) ((P) i) (A.productEquiv t b p j c u x i)).val ≫
      extensionProjection (F i) p =
      A.part t i ≫ (universalFamily b p (basePoints W (scalarMap (k := k) L) t x)).val := by
  let y := (A.restrictFamily t p)
    (universalFamily b p (basePoints W (scalarMap (k := k) L) t x)) i
  let B := basePoints p (scalarMap (k := K) (F i)) (extensionStructure (F i) t)
  let E := pointsEquiv (c i) ((P) i) (i := u i) t
  exact congrArg Subtype.val
    ((congrArg B (E.apply_symm_apply (B.symm y))).trans (B.apply_symm_apply y))

/-- The projection of the product is the image of the identity section. -/
def factorProjection (i : I) : OverHom W' (V i) :=
  A.productEquiv W' b p j c u ⟨𝟙 _,Category.id_comp _⟩ i

theorem productEquiv_proj (x : OverHom t W') (i : I) :
    A.productEquiv t b p j c u x i = overComp x (A.factorProjection b p j c u i) := by
  apply universalFamily_injective (c i) ((P) i) t
  let id' : OverHom W' W' := ⟨𝟙 _,Category.id_comp _⟩
  let z := basePoints W (scalarMap (k := k) L) W' id'
  have he : basePoints W (scalarMap (k := k) L) t x =
      overComp (below (k := k) W' x) z :=
    Subtype.ext (by change _ = _ ≫ 𝟙 _ ≫ _; rw [Category.id_comp]; rfl)
  rw [universalFamily_natural]
  apply Subtype.ext
  apply pullback.hom_ext
  · change _ ≫ extensionProjection (F i) p =
      (_ ≫ (universalFamily (c i) ((P) i) (A.productEquiv W' b p j c u id' i)).val) ≫
        extensionProjection (F i) p
    rw [productEquiv_eval,Category.assoc,productEquiv_eval,he,universalFamily_natural]
    exact A.part_natural_assoc W' x i _
  · exact (universalFamily _ _ _).property.trans (overComp _ _).property.symm

/-- The actual product of schemes over L. -/
def schemeProduct : SchemeProduct V W' where
  proj := A.factorProjection b p j c u
  universal {S} s := by
    have H : (fun x : OverHom s W' => fun i => overComp x (A.factorProjection b p j c u i)) =
        (A.productEquiv s b p j c u : OverHom s W' → ∀ i, OverHom s (V i)) :=
      funext fun x => funext fun i => (A.productEquiv_proj s b p j c u x i).symm
    rw [H]
    exact Equiv.bijective _

end ConjectureE.Transfer.Weil.TensorFactors
