import Transfer.BirationalGlue
import Transfer.BirationalLocal

/-! # Elimination of indeterminacy with universal Chow control -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
open scoped Polynomial
namespace ConjectureE.Transfer.Birational
open GeometricModels.Modification ZeroCycle Family Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k K : Type} [Field k] [Field K]

open Scheme.IdealSheafData
open Scheme.BlowUpSequence

open ConjectureEGeometry.AuxiliaryProduct
open TopologicalSpace CurveMap ChowFiniteOrder ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra
variable [AlgebraicGeometry.IsIntegral X] [CharZero k]

theorem resolve_projective (p : X ⟶ SheafLift.space k) (hp : Variety p)
    {m : ℕ} (a : Spec X.functionField ⟶ Proj (projGrading k m))
    (ha : a ≫ projectiveStructure k m = genericMorphism X ≫ p) :
    ∃ (V : Scheme.{0}) (f : V ⟶ X) (b : V ⟶ Proj (projGrading k m))
        (hv : Variety (f ≫ p)) (hf : Universal f),
      letI := hv.integral
      letI := hf.dominant
      b ≫ projectiveStructure k m = f ≫ p ∧ genericMorphism V ≫ b = genericMap f ≫ a := by
  let c := Spec.preimage (genericMorphism X ≫ p)
  have hc : Spec.map c = genericMorphism X ≫ p := Spec.map_preimage _
  obtain ⟨y,i,hi,hy⟩ := exists_coordinates c.hom a (ha.trans hc.symm)
  obtain ⟨V,f,hv,hf,h⟩ := regularize p hp y i hi
  haveI := hv.integral
  haveI := hf.dominant
  haveI := ProjectiveSpace.proper k m
  haveI : (Proj (projGrading k m)).IsSeparated := by
    constructor
    rw [← terminal.comp_from (projectiveStructure k m)]
    infer_instance
  suffices ∃ b, b ≫ projectiveStructure k m = f ≫ p ∧
      genericMorphism V ≫ b = genericMap f ≫ a by
    obtain ⟨b,hb⟩ := this
    exact ⟨V,f,b,hv,hf,hb⟩
  apply extend (f ≫ p) _ _ (by rw [Category.assoc,ha,← Category.assoc]; exact pull_spec_assoc f p)
  intro x
  obtain ⟨v,j,hj,he⟩ := h x
  let d := Spec.preimage (V.fromSpecStalk x ≫ f ≫ p)
  have hd : Spec.map d = V.fromSpecStalk x ≫ f ≫ p := Spec.map_preimage _
  let r := algebraMap (V.presheaf.stalk x) V.functionField
  have er : Spec.map (CommRingCat.ofHom r) ≫ V.fromSpecStalk x = genericMorphism V :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      (show genericPoint V ⤳ x from (genericPoint_spec V).specializes trivial)
  have ec : r.comp d.hom = (pull f).comp c.hom := by
    suffices d ≫ CommRingCat.ofHom r = c ≫ CommRingCat.ofHom (pull f) from
      congrArg CommRingCat.Hom.hom this
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_comp,hc,hd,← Category.assoc,er,pull_spec_assoc]
  refine ⟨affinePoint d.hom v j hj,?_,?_⟩
  · rw [affinePoint_over]
    exact hd
  rw [hy,affinePoint_natural,genericMap,affinePoint_natural,ec]
  exact affinePoint_scaled _ _ _ (pull f (y j)) he _ _ _ _

/-- Eliminate indeterminacy by a proper morphism inducing a bijection on
zero-cycles modulo rational equivalence over every extension. -/
theorem resolve (p : X ⟶ SheafLift.space k) (hp : Variety p)
    (q : Y ⟶ SheafLift.space k) (hq : ProjectiveOver q)
    (a : Spec X.functionField ⟶ Y) (ha : a ≫ q = genericMorphism X ≫ p) :
    ∃ (V : Scheme.{0}) (f : V ⟶ X) (g : V ⟶ Y)
        (hv : Variety (f ≫ p)) (hf : Universal f),
      letI := hv.integral
      letI := hf.dominant
      g ≫ q = f ≫ p ∧ genericMorphism V ≫ g = genericMap f ≫ a := by
  obtain ⟨m,j,hj,hq⟩ := hq
  obtain ⟨V,f,b,hv,hf,hb,hb'⟩ := resolve_projective p hp (a ≫ j)
    (by rw [Category.assoc,hq,ha])
  haveI := hv.integral
  haveI := hf.dominant
  obtain ⟨g,hg,hg'⟩ := factor_closed j b (genericMap f ≫ a) (by rw [hb',Category.assoc])
  exact ⟨V,f,g,hv,hf,by rw [← hq,← Category.assoc,hg,hb],hg'⟩

end
end ConjectureE.Transfer.Birational
