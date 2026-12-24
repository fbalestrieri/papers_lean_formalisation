import ConjectureEGeometry.WeilSplitting

/-! # The Weil restriction after a splitting extension is the product of the conjugates -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureEGeometry.ProjectiveWeil
open WeilAffine ZeroCycles
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    {J : Type u} [Finite J] (e : L ⊗[k] K ≃ₐ[L] (J → L))
    {T S X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (t : T ⟶ Spec (.of L))

def basePoints {A B C S : Scheme.{u}} (p : A ⟶ C) (g : B ⟶ C) (s : S ⟶ B) :
    OverHom s (pullback.snd p g) ≃ OverHom (s ≫ g) p where
  toFun x := ⟨x.val ≫ pullback.fst _ _,by rw [Category.assoc,pullback.condition,← Category.assoc,x.property]⟩
  invFun x := ⟨pullback.lift x.val s x.property,pullback.lift_snd ..⟩
  left_inv x := Subtype.ext (pullback.hom_ext (pullback.lift_fst ..) ((pullback.lift_snd ..).trans x.property.symm))
  right_inv x := Subtype.ext (pullback.lift_fst ..)

def componentPoints : OverHom (extensionStructure K (t ≫ scalarMap (k := k) L)) p ≃
    (∀ j, OverHom (t ≫ rho e j) p) where
  toFun x j := ⟨component e t j ≫ x.val,by rw [Category.assoc,x.property,component_structure]⟩
  invFun f := ⟨Cofan.IsColimit.desc (componentColimit e t) (fun j => (f j).val),by
    apply Cofan.IsColimit.hom_ext (componentColimit e t)
    intro j
    rw [Cofan.IsColimit.fac_assoc,(f j).property]; exact (component_structure e t j).symm⟩
  left_inv x := Subtype.ext (Cofan.IsColimit.hom_ext (componentColimit e t) _ _ (fun j => Cofan.IsColimit.fac _ _ j))
  right_inv f := funext (fun j => Subtype.ext (Cofan.IsColimit.fac (componentColimit e t) (fun j => (f j).val) j))

variable {s : S ⟶ Spec (.of L)}
private def below (a : OverHom s t) : OverHom (s ≫ scalarMap (k := k) L) (t ≫ scalarMap (k := k) L) :=
  ⟨a.val,by rw [← Category.assoc,a.property]⟩

omit [Finite J] in
@[reassoc] private theorem component_natural (a : OverHom s t) (j : J) :
    component e s j ≫ (extendOverHom K (below (k := k) t a)).val = a.val ≫ component e t j := by
  apply pullback.hom_ext
  · change (_ ≫ WeilEvaluation.relativeMap K _ _ _) ≫ extensionProjection K _ = _
    rw [Category.assoc,WeilEvaluation.relativeMap_projection,component_projection_assoc,Category.assoc]
    exact (Category.comp_id _).symm.trans (congrArg (a.val ≫ ·) (component_projection e t j).symm)
  · change (_ ≫ WeilEvaluation.relativeMap K _ _ _) ≫ extensionStructure K _ = _
    rw [Category.assoc,WeilEvaluation.relativeMap_structure,component_structure,Category.assoc]
    erw [component_structure]
    exact (congrArg (· ≫ rho e j) a.property.symm).trans (Category.assoc ..)

variable {ι σ : Type u} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)} [IsClosedImmersion i] [Infinite K]

local notation "W" => structureMap b p (i := i)
local notation "W'" => extensionStructure L W

/-- The factor indexed by j is the base change along the corresponding embedding of K. -/
abbrev conjugate (j : J) := pullback.snd p (rho e j)

def splitPoints : OverHom t W' ≃ (∀ j, OverHom t (conjugate e p j)) :=
  (basePoints W (scalarMap (k := k) L) t).trans <|
    (pointsEquiv b p (t ≫ scalarMap (k := k) L)).trans <|
      (componentPoints e p t).trans (Equiv.piCongrRight fun j => (basePoints p (rho e j) t).symm)

/-- The j-th projection of the product on all test schemes. -/
def productProjection (j : J) : OverHom W' (conjugate e p j) :=
  splitPoints e p W' b (⟨𝟙 _,Category.id_comp _⟩ : OverHom W' W') j

theorem splitPoints_is_projection (a : OverHom t W') (j : J) :
    splitPoints e p t b a j = overComp a (productProjection e p b j) := by
  apply Subtype.ext
  apply pullback.hom_ext
  · let z : OverHom (W' ≫ scalarMap (k := k) L) W := basePoints W _ W' ⟨𝟙 _,Category.id_comp _⟩
    have heq : basePoints W (scalarMap (k := k) L) t a = overComp (below (k := k) W' a) z :=
      Subtype.ext (by change _ = _ ≫ 𝟙 _ ≫ _; rw [Category.id_comp]; rfl)
    have nat := congrArg Subtype.val (universalFamily_natural b p (below (k := k) W' a) z)
    change (pullback.lift _ _ _ ≫ pullback.fst _ _) = (a.val ≫ pullback.lift _ _ _) ≫ pullback.fst _ _
    rw [pullback.lift_fst,Category.assoc,pullback.lift_fst]
    change component e t j ≫ (universalFamily b p (basePoints W (scalarMap (k := k) L) t a)).val = a.val ≫ component e W' j ≫ (universalFamily b p z).val
    rw [heq,nat]
    change _ ≫ _ ≫ _ = _
    rw [component_natural_assoc (e := e) (t := W') a j]
  · exact ((splitPoints e p t b a j).property).trans (overComp a (productProjection e p b j)).property.symm

def productFan : Fan (fun j => Over.mk (conjugate e p j)) :=
  Fan.mk (Over.mk W') fun j => Over.homMk (productProjection e p b j).val (productProjection e p b j).property

/-- The base-changed Weil scheme is a product in the category of L-schemes. -/
def productLimit : IsLimit (productFan e p b (i := i)) := by
  let E (s : Fan (fun j => Over.mk (conjugate e p j))) := splitPoints e p s.pt.hom b (i := i)
  let F (s : Fan (fun j => Over.mk (conjugate e p j))) (j : J) : OverHom s.pt.hom (conjugate e p j) := ⟨(s.proj j).left, Over.w _⟩
  refine Fan.IsLimit.mk _ (fun s => Over.homMk ((E s).symm (F s)).val ((E s).symm (F s)).property) ?_ ?_
  · intro s j
    apply Over.OverMorphism.ext
    have H := (congrFun ((E s).apply_symm_apply (F s)) j)
    exact congrArg Subtype.val ((splitPoints_is_projection e p s.pt.hom b _ j).symm.trans H)
  · intro s m hm
    apply Over.OverMorphism.ext
    apply congrArg Subtype.val (show (⟨m.left,Over.w m⟩ : OverHom s.pt.hom W') = (E s).symm (F s) from ?_)
    apply (E s).injective
    rw [Equiv.apply_symm_apply]
    funext j
    rw [show (E s) = splitPoints e p s.pt.hom b from rfl,splitPoints_is_projection]
    exact Subtype.ext (congrArg (fun h => h.left) (hm j))

end
end ConjectureEGeometry.ProjectiveWeil
