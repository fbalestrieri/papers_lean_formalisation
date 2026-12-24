import ConjectureE.GeometricCohomology.GenericRatio
import ConjectureE.GeometricCohomology.ParameterProduct
import ConjectureE.GeometricCohomology.RatioCharts

/-! # The projective ratio map at the generic point -/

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

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {i : D ⟶ X} {E : Type} [Field E]
    {Q : Fin (r+1) → MvPolynomial (Fin (n+1)) k}

theorem normalize_vector (s : Fin (r+1) → E) {l : Fin (r+1)} (hl : s l ≠ 0)
    (a : Fin (r+1)) :
    coordinates l (fun t => s (l.succAbove t) / s l) a = s a / s l := by
  refine Fin.succAboveCases l ?_ (fun _ => ?_) a
  · rw [coordinates_self,div_self hl]
  · rw [coordinates_other]

theorem same_projective_point (c : k →+* E) (s : Fin (r+1) → E)
    {l z : Fin (r+1)} (hl : s l ≠ 0) (hz : s z ≠ 0) :
    sp (eval₂Hom c (fun t => s (l.succAbove t) / s l)) ≫ parameterChart k l =
      sp (eval₂Hom c (fun t => s (z.succAbove t) / s z)) ≫ parameterChart k z := by
  rw [parameterChart_point,parameterChart_point]
  apply affinePoint_scaled c _ _ (s l / s z)
  intro a
  rw [normalize_vector s hz,normalize_vector s hl]
  field_simp

theorem generic_graph [IsIntegral X] [Infinite k] [IsClosedImmersion i] [Nonempty D]
    [IsAffineHom j] [SmoothOfRelativeDimension (m+r+1) p]
    [SmoothOfRelativeDimension m (i ≫ p)]
    (hj : j ≫ projectiveStructure k n = p) (hi : ZeroScheme i j p Q)
    (hQ : ∀ l, (Q l).IsHomogeneous d) (hd : 0 < d)
    (η : Spec (.of E) ⟶ X) [IsDominant η] :
    ∃ a : Spec (.of E) ⟶ parameterProduct p r,
      a ≫ baseMap p r = η ∧ ∀ l (B : RatioChart j p Q l),
        ∃ b : Spec (.of E) ⟶ B.Z, IsSchemeTheoreticallyDominant b ∧
          b ≫ B.u ≫ chartIn p l = a := by
  obtain ⟨c,hc⟩ := sp_surjective (η ≫ p)
  obtain ⟨v,t,h,hv⟩ := exists_coordinates c (η ≫ j) (by rw [Category.assoc,hj]; exact hc.symm)
  let s (l) := eval₂Hom c v (Q l)
  have he (l) (B : RatioChart j p Q l) :
      s l ≠ 0 ∧ ∃ b : Spec (.of E) ⟶ B.Z, IsSchemeTheoreticallyDominant b ∧
        b ≫ ambient B.u = η ∧ b ≫ projection B.u =
          sp (eval₂Hom c (fun t => s (l.succAbove t) / s l)) :=
    B.equations.generic_coordinates (m := m) hj (hi.reorder l) (hQ l)
      (fun z => hQ (l.succAbove z)) hd hv hc.symm
  obtain ⟨B⟩ := RatioChart.exists_chart (j := j) p hQ 0
  obtain ⟨h0,w,_,hw,hw'⟩ := he 0 B
  refine ⟨w ≫ B.u ≫ chartIn p 0,?_,?_⟩
  · rw [Category.assoc,Category.assoc,chartIn_base]
    exact hw
  intro l B'
  obtain ⟨hl,b,hb,hb',hb''⟩ := he l B'
  refine ⟨b,hb,?_⟩
  apply pullback.hom_ext
  · simp only [Category.assoc,chartIn_base]
    exact hb'.trans hw.symm
  · simp only [Category.assoc,chartIn_parameter]
    change b ≫ B'.u ≫ second (Fin r) p ≫ _ = w ≫ B.u ≫ second (Fin r) p ≫ _
    rw [← Category.assoc B'.u,← Category.assoc b,hb'',← Category.assoc B.u,
      ← Category.assoc w,hw']
    exact same_projective_point c s hl h0

end
end ConjectureE.GeometricCohomology
