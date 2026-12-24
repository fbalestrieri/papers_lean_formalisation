import ConjectureE.GeometricCohomology.Restriction.PolynomialSections

/-! # Restriction of algebraic and analytic projective sections -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

open Cartan CategoryTheory.Limits ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
  {i : Y ⟶ X} {F : MvPolynomial (Fin (n+1)) ℂ} {ι : Type}

local notation "Idx" => Fin (n+1)
local notation "Poly" => MvPolynomial Idx ℂ
variable (hj : j ≫ projectiveStructure ℂ n = p) {l t : Fin (n+1)} {k : ℕ}

include hj in
theorem overCut (i : Y ⟶ X) : (i ≫ j) ≫ projectiveStructure ℂ n = i ≫ p := by
  rw [Category.assoc,hj]

theorem over_eq (i : Y ⟶ X) (y : Pt (i ≫ p)) :
    overMap (i ≫ j) (overCut hj i) y = overMap j hj (overMap i rfl y) :=
  Subtype.ext (Category.assoc ..).symm

theorem patch_pull (i : Y ⟶ X) (l : Idx) :
    patch (overCut hj i) l = overMap i rfl ⁻¹' patch hj l := by
  ext y
  change overMap (i ≫ j) (overCut hj i) y ∈ (parameterHomeo l).target ↔
    overMap j hj (overMap i rfl y) ∈ (parameterHomeo l).target
  rw [over_eq hj i]

theorem ratio_pull (i : Y ⟶ X) (l t : Idx) (y : Pt (i ≫ p)) :
    ratio (overCut hj i) l t y = ratio hj l t (overMap i rfl y) := by
  rw [ratio,ratio,over_eq]

theorem value_pull (i : Y ⟶ X) (l : Idx) (y : Pt (i ≫ p)) (F : Poly) :
    value (overCut hj i) l F y = value hj l F (overMap i rfl y) := by
  simp only [value,ratio_pull hj i]

def cutSection (i : Y ⟶ X) (d : ℕ) :
    LocalSections hj d →ₗ[ℂ] LocalSections (overCut hj i) d where
  toFun s := by
    refine ⟨fun a => s.val a ∘ overMap i rfl,?_,?_,?_⟩
    · intro a
      change Hol _ _ (patch (overCut hj i) a)
      rw [patch_pull hj i]
      exact (s.2.1 a).comp (fun y _ => (arrow i rfl).hol y) (fun _ h => h)
    · intro a y hy
      exact s.2.2.1 _ _ (show overMap i rfl y ∉ patch hj a by rwa [← Set.mem_preimage,← patch_pull])
    intro a b y ha hb
    change s.val a _ = ratio (overCut hj i) a b y ^ d * s.val b _
    rw [ratio_pull]
    exact s.2.2.2 a b _ (show overMap i rfl y ∈ patch hj a by rwa [← Set.mem_preimage,← patch_pull])
      (show overMap i rfl y ∈ patch hj b by rwa [← Set.mem_preimage,← patch_pull])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cutSection_apply (i : Y ⟶ X) (s : LocalSections hj d) (a : Idx) (y : Pt (i ≫ p)) :
    (cutSection hj i d s).val a y = s.val a (overMap i rfl y) := rfl

theorem cutSection_polynomial (i : Y ⟶ X) {s : LocalSections hj d}
    (hs : s ∈ polynomial hj d) :
    cutSection hj i d s ∈ polynomial (overCut hj i) d := by
  obtain ⟨P,hP,h⟩ := hs
  refine ⟨P,hP,fun a y hy => ?_⟩
  rw [cutSection_apply,value_pull]
  exact h _ _ (by rwa [← Set.mem_preimage,← patch_pull])

def cutPoly (i : Y ⟶ X) (d : ℕ) : polynomial hj d →ₗ[ℂ] polynomial (overCut hj i) d :=
  ((cutSection hj i d).comp (polynomial hj d).subtype).codRestrict _
    (fun s => cutSection_polynomial hj i s.2)

theorem cutPoly_surjective (i : Y ⟶ X) (d : ℕ) : Function.Surjective (cutPoly hj i d) := by
  rintro ⟨s,P,hP,h⟩
  refine ⟨⟨polySection hj hP,polySection_mem hj hP⟩,Subtype.ext (Line.section_ext ?_)⟩
  intro a y hy
  change (cutSection hj i d (polySection hj hP)).val a y = _
  rw [cutSection_apply,h _ _ hy,value_pull]
  exact polySection_apply hP (by rwa [← Set.mem_preimage,← patch_pull])

variable {hj}

theorem cut_multiply (H : Cut i j p F) (hF : F.IsHomogeneous 1)
    (s : LocalSections hj d) :
    cutSection hj i (d+1) (multiply (polySection hj hF) d s) = 0 := by
  refine Line.section_ext fun a y hy => ?_
  have h : overMap i rfl y ∈ patch hj a := by rwa [← Set.mem_preimage,← patch_pull]
  rw [cutSection_apply,multiply_apply,polySection_apply hF h,(value_cut H h).mpr ⟨y,rfl⟩,mul_zero]
  rfl

theorem cut_multiply_poly (H : Cut i j p F) (hF : F.IsHomogeneous 1)
    (s : polynomial hj d) :
    cutPoly hj i (d+1) (multiplyPoly (polySection_mem hj hF) d s) = 0 :=
  Subtype.ext (cut_multiply H hF s.val)
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
