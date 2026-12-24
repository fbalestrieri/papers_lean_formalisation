import ConjectureE.GeometricCohomology.Jets.ClosedEmbedding

/-! # Complex points commute with products -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
namespace Analytification
variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open CategoryTheory.Limits
open scoped TensorProduct

variable (p : X ⟶ Spec CField) (q : Y ⟶ Spec CField)

abbrev productMap := pullback.fst p q ≫ p

def productPt (z : Pt p × Pt q) : Pt (productMap p q) :=
  ⟨pullback.lift (morphism z.1) (morphism z.2)
    ((pt_over z.1).trans (pt_over z.2).symm),by
    change pullback.lift _ _ _ ≫ pullback.fst p q ≫ p = _
    rw [pullback.lift_fst_assoc]
    exact pt_over z.1⟩

theorem product_fst (z : Pt p × Pt q) :
    morphism (productPt p q z) ≫ pullback.fst p q = morphism z.1 := pullback.lift_fst ..

theorem product_snd (z : Pt p × Pt q) :
    morphism (productPt p q z) ≫ pullback.snd p q = morphism z.2 := pullback.lift_snd ..

section

variable [Algebra ℂ A] [Algebra ℂ B]

def tensorPoint (z : (A →ₐ[ℂ] ℂ) × (B →ₐ[ℂ] ℂ)) : A ⊗[ℂ] B →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift z.1 z.2 (fun _ _ => Commute.all ..)

theorem tensorPoint_continuous : Continuous (tensorPoint (A := A) (B := B)) := by
  apply continuous_character.mpr
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact continuous_const
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | tmul x y =>
    simp only [tensorPoint,Algebra.TensorProduct.lift_tmul]
    exact ((eval_continuous x).comp continuous_fst).mul ((eval_continuous y).comp continuous_snd)

abbrev includeA (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] :
    A →ₐ[ℂ] A ⊗[ℂ] B := Algebra.TensorProduct.includeLeft

abbrev includeB (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] :
    B →ₐ[ℂ] A ⊗[ℂ] B := Algebra.TensorProduct.includeRight

theorem tensorPoint_fst (z : (A →ₐ[ℂ] ℂ) × (B →ₐ[ℂ] ℂ)) :
    (tensorPoint z).toRingHom.comp (includeA A B).toRingHom = z.1.toRingHom := by
  ext a
  simp [tensorPoint,includeA]

theorem tensorPoint_snd (z : (A →ₐ[ℂ] ℂ) × (B →ₐ[ℂ] ℂ)) :
    (tensorPoint z).toRingHom.comp (includeB A B).toRingHom = z.2.toRingHom := by
  ext b
  simp [tensorPoint,includeB]

theorem product_chart (i : Spec (.of A) ⟶ X) (hi : i ≫ p = sp (algebraMap ℂ A))
    (j : Spec (.of B) ⟶ Y) (hj : j ≫ q = sp (algebraMap ℂ B)) :
    Continuous (productPt p q ∘ Prod.map (point i hi) (point j hj)) := by
  let a := sp (includeA A B).toRingHom ≫ i
  let b := sp (includeB A B).toRingHom ≫ j
  have ha : a ≫ p = sp (algebraMap ℂ (A ⊗[ℂ] B)) := by
    rw [show a = _ from rfl,Category.assoc,hi,sp_comp]
    exact congrArg sp (includeA A B).comp_algebraMap
  have hb : b ≫ q = sp (algebraMap ℂ (A ⊗[ℂ] B)) := by
    rw [show b = _ from rfl,Category.assoc,hj,sp_comp]
    exact congrArg sp (includeB A B).comp_algebraMap
  let k := pullback.lift a b (ha.trans hb.symm)
  have hk : k ≫ productMap p q = sp (algebraMap ℂ (A ⊗[ℂ] B)) :=
    (pullback.lift_fst_assoc ..).trans ha
  have he : productPt p q ∘ Prod.map (point i hi) (point j hj) = point k hk ∘ tensorPoint := by
    funext z
    apply Subtype.ext
    change morphism (productPt p q _) = sp (tensorPoint z).toRingHom ≫ k
    apply pullback.hom_ext
    · rw [product_fst,Category.assoc,pullback.lift_fst,show a = _ from rfl,
        ← Category.assoc,sp_comp,tensorPoint_fst]
      rfl
    · rw [product_snd,Category.assoc,pullback.lift_snd,show b = _ from rfl,
        ← Category.assoc,sp_comp,tensorPoint_snd]
      rfl
  rw [he]
  exact (point_continuous k hk).comp tensorPoint_continuous

end

theorem product_continuous : Continuous (productPt p q) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  obtain ⟨A,i,hi,hx,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show support x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨B,j,hj,hy,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show support y ∈ (⊤ : Y.Opens) from trivial)
  letI : Algebra ℂ A := (Spec.preimage (i ≫ p)).hom.toAlgebra
  letI : Algebra ℂ B := (Spec.preimage (j ≫ q)).hom.toAlgebra
  have h₁ : i ≫ p = sp (algebraMap ℂ A) := (Spec.map_preimage _).symm
  have h₂ : j ≫ q = sp (algebraMap ℂ B) := (Spec.map_preimage _).symm
  obtain ⟨v,rfl⟩ := point_morphism (p := p) (A := A) i h₁ x hx
  obtain ⟨w,rfl⟩ := point_morphism (p := q) (A := B) j h₂ y hy
  exact (((point_embedding (A := A) i h₁).prodMap (point_embedding (A := B) j h₂)).continuousAt_iff
    (g := productPt p q) (x := (v,w))).mp
    ((product_chart (A := A) (B := B) p q i h₁ j h₂).continuousAt (x := (v,w)))

def productHomeo : Pt p × Pt q ≃ₜ Pt (productMap p q) where
  toFun := productPt p q
  invFun x := (overMap (pullback.fst p q) rfl x,
    overMap (pullback.snd p q) pullback.condition.symm x)
  left_inv z := Prod.ext (Subtype.ext (product_fst p q z)) (Subtype.ext (product_snd p q z))
  right_inv _ := Subtype.ext (pullback.hom_ext (product_fst p q _) (product_snd p q _))
  continuous_toFun := product_continuous p q
  continuous_invFun := (overMap_continuous _ _).prodMk (overMap_continuous _ _)

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
