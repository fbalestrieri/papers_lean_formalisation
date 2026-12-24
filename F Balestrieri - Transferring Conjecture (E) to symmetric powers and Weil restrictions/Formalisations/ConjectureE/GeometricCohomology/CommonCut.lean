import ConjectureE.GeometricCohomology.FibreEquations

/-! # The common curve on every parameter fibre is a positive-degree section -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
     {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {i : D ⟶ X} {Q : Fin (r+1) → MvPolynomial (Fin (n+1)) k}

namespace ProjectiveGraph
variable (A : ProjectiveGraph j p Q)

variable {K : Type} [Field K] {c : k →+* K}
    {t : Spec (.of K) ⟶ Proj (projGrading k r)}
    {w : Y ⟶ A.Z} {q : Y ⟶ Spec (.of K)}
    {J : pullback p (sp c) ⟶ Proj (projGrading K n)}
    {s : Fin (r+1) → K} {l : Fin (r+1)} {h : s l = 1}

theorem common_equations (hi : ZeroScheme i j p Q)
    (hJ : J ≫ projectiveStructure K n = pullback.snd p (sp c))
    (hJ' : J ≫ reduceScalars (sp c) n = pullback.fst p (sp c) ≫ j) :
    ZeroScheme (overMap i p (sp c)) J (pullback.snd p (sp c)) (fun l => MvPolynomial.map c (Q l)) := by
  intro R _ x b b' v a ha hx hx'
  have hb : b' = b := by
    apply sp_inj
    rw [← hx,← hJ,← Category.assoc,hx',affinePoint_over]
  subst b'
  have he : (x ≫ pullback.fst p (sp c)) ≫ p = sp (b.comp c) := by
    rw [Category.assoc,pullback.condition,← Category.assoc,hx,sp_comp]
  have hv : (x ≫ pullback.fst p (sp c)) ≫ j = affinePoint (b.comp c) v a ha := by
    rw [Category.assoc,← hJ',← Category.assoc,hx']
    exact reduceScalars_affinePoint _ n b _ (sp_comp ..) v a ha
  rw [factors_square (over_square i p (sp c)),hi R _ _ _ _ _ ha he hv]
  simp only [Hypersurface.eval_map]

theorem common_and_forms (hi : ZeroScheme i j p Q)
    (hJ : J ≫ projectiveStructure K n = pullback.snd p (sp c))
    (hJ' : J ≫ reduceScalars (sp c) n = pullback.fst p (sp c) ≫ j) :
    ZeroScheme (overMap i p (sp c)) J (pullback.snd p (sp c))
      (Fin.cons (MvPolynomial.map c (Q l)) (fibreForms c Q s l)) := by
  intro R _ x b b' v a ha hx hx'
  rw [common_equations hi hJ hJ' R _ _ _ _ _ ha hx hx',Fin.forall_iff_succAbove l,
    Fin.forall_fin_succ]
  refine and_congr_right fun hz => ?_
  rw [Hypersurface.eval_map] at hz
  simp only [Fin.cons_succ,Hypersurface.eval_map,fibreForms_eval,hz,mul_zero,sub_zero]

/-- The extra equation cuts out the common zero subscheme inside
the member, including on all nonreduced tests. -/
theorem cut_last {f : Poly k} {a : Y ⟶ X} [Mono a] {b : D ⟶ Y} (hb : b ≫ a = i)
    (hi : ZeroScheme i j p (Fin.cons f F)) (ha : ZeroScheme a j p F) :
    Cut b (a ≫ j) (a ≫ p) f := by
  intro R _ x c d v l h hx hx' S _ z
  rw [← Category.assoc] at hx hx'
  have hu := ha.affine hx hx' z
  have he := hi.affine hx hx' z
  rw [Fin.forall_fin_succ] at he
  constructor
  · rintro ⟨y,hy⟩
    exact (he.mp ⟨y,by rw [← hb,← Category.assoc,hy,Category.assoc]⟩).1
  · intro hm
    obtain ⟨y,hy⟩ := he.mpr ⟨hm,hu.mp ⟨sp z ≫ x,Category.assoc ..⟩⟩
    exact ⟨y,by rw [← cancel_mono a,Category.assoc,hb,hy,Category.assoc]⟩

theorem common_cut [IsClosedImmersion i] [IsAffineHom j]
    (hi : ZeroScheme i j p Q) (hQ : ∀ l, (Q l).IsHomogeneous d)
    (sq : IsPullback w q A.f t) (ht : t ≫ projectiveStructure k r = sp c)
    (he : t = affinePoint c s l h)
    (hJ : J ≫ projectiveStructure K n = pullback.snd p (sp c))
    (hJ' : J ≫ reduceScalars (sp c) n = pullback.fst p (sp c) ≫ j) :
    ∃ b : pullback (i ≫ p) (sp c) ⟶ Y, IsClosedImmersion b ∧
      b ≫ A.fibreIn sq ht = overMap i p (sp c) ∧
      Cut b (A.fibreIn sq ht ≫ J) q (MvPolynomial.map c (Q l)) := by
  obtain ⟨b,hb⟩ := A.common_fibre hi hQ sq ht
  haveI : IsClosedImmersion (b ≫ A.fibreIn sq ht) := by
    rw [hb]
    exact MorphismProperty.of_isPullback (over_square i p (sp c))
      (inferInstanceAs (IsClosedImmersion i))
  refine ⟨b,IsClosedImmersion.of_comp b (A.fibreIn sq ht),hb,?_⟩
  have H := cut_last hb (common_and_forms hi hJ hJ') (A.fibre_equations hQ sq ht he hJ hJ')
  rwa [A.fibreIn_over] at H

end ProjectiveGraph

end
end ConjectureE.GeometricCohomology
