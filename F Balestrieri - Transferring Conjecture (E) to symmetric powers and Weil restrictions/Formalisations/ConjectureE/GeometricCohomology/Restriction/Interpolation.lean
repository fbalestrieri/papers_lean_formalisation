import ConjectureE.GeometricCohomology.Restriction.PolynomialSections

/-! # Homogeneous interpolation on a finite projective set -/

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

open MvPolynomial
variable {hj} [IsClosedImmersion j]

theorem separates {x y : Pt p} (hx : x ∈ patch hj l) (hy : y ∈ patch hj t) (h : x ≠ y) :
    ∃ P : Poly, P.IsHomogeneous 1 ∧ value hj l P x ≠ 0 ∧ value hj t P y = 0 := by
  have H : ∃ b, ratio hj t b y ≠ ratio hj t l y * ratio hj l b x := by
    by_contra! h'
    apply h
    apply Subtype.ext
    apply (cancel_mono j).mp
    change morphism x ≫ j = morphism y ≫ j
    rw [ratio_point hx,ratio_point hy]
    exact affinePoint_scaled _ _ _ _ h' _ _ _ _
  obtain ⟨b,hb⟩ := H
  let P := MvPolynomial.C (ratio hj t b y) * MvPolynomial.X l -
    MvPolynomial.C (ratio hj t l y) * MvPolynomial.X b
  refine ⟨P,?_,?_,?_⟩
  · exact ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).sub
      ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _))
  · simpa only [P,value,map_sub,map_mul,eval_C,eval_X,ratio_self,mul_one] using sub_ne_zero.mpr hb
  simp only [P,value,map_sub,map_mul,eval_C,eval_X,mul_comm (ratio hj t b y),sub_self]

theorem delta_at [Fintype (Pt p)] (h : Fintype.card (Pt p) ≤ d)
    {x : Pt p} (hx : x ∈ patch hj l) :
    ∃ P : Poly, P.IsHomogeneous d ∧ value hj l P x ≠ 0 ∧
      ∀ y, x ≠ y → ∀ t, y ∈ patch hj t → value hj t P y = 0 := by
  classical
  have H (y) : ∃ P : Poly, P.IsHomogeneous 1 ∧ value hj l P x ≠ 0 ∧
      (x ≠ y → ∀ t, y ∈ patch hj t → value hj t P y = 0) := by
    by_cases he : x = y
    · exact ⟨MvPolynomial.X l,isHomogeneous_X _ _,
        by simp [value,ratio_self],fun h => (h he).elim⟩
    obtain ⟨t,ht⟩ := patch_cover hj y
    obtain ⟨P,hP,hx',ht'⟩ := separates hx ht he
    exact ⟨P,hP,hx',fun _ _ ha => by rw [value_scale ha ht hP,ht',mul_zero]⟩
  choose L hL hv hz using H
  let a := d - Fintype.card (Pt p)
  let Q : Poly := MvPolynomial.X l ^ a
  have hQ : Q.IsHomogeneous a := by simpa [Q] using (isHomogeneous_X ℂ l).pow a
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ L (fun _ => 1) (fun y _ => hL y)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hp
  refine ⟨(∏ y, L y) * Q,by simpa [a,Nat.add_sub_of_le h] using hp.mul hQ,?_,?_⟩
  · simp only [value,map_mul,map_prod,Q,map_pow,eval_X,ratio_self,one_pow,mul_one]
    exact Finset.prod_ne_zero_iff.mpr fun y _ => hv y
  intro y he t ht
  simp only [value,map_mul,map_prod]
  exact mul_eq_zero_of_left (Finset.prod_eq_zero (f := fun z => value hj t (L z) y)
    (Finset.mem_univ y) (hz y he t ht)) _

theorem interpolate [Fintype (Pt p)] (h : Fintype.card (Pt p) ≤ d)
    (s : LocalSections hj d) : s ∈ polynomial hj d := by
  classical
  choose i hi using patch_cover hj
  choose P hP hn hz using fun x => delta_at h (hi x)
  let c (x : Pt p) := s.val (i x) x / value hj (i x) (P x) x
  let t (x : Pt p) := c x • polySection hj (hP x)
  have he : s = ∑ x, t x := by
    refine Line.section_ext fun a y hy => ?_
    rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_apply,Finset.sum_eq_single y]
    · have h' : (t y).val (i y) y = s.val (i y) y := by
        change c y * _ = _
        rw [polySection_apply (hP y) (hi y),div_mul_cancel₀ _ (hn y)]
      rw [s.2.2.2 a (i y) y hy (hi y),(t y).2.2.2 a (i y) y hy (hi y),h']
    · intro x _ hxy
      change c x * _ = _
      rw [polySection_apply (hP x) hy,hz _ _ hxy a hy,mul_zero]
    · simp
  rw [he]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ (c x) (polySection_mem hj (hP x))
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
