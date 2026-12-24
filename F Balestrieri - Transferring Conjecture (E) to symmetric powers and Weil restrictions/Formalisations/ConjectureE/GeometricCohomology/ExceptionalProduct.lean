import ConjectureE.GeometricCohomology.ProjectiveGraph

/-! # The global exceptional product and its constant sections -/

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

variable {g : MvPolynomial (Fin (n+1)) k}

variable {i : D ⟶ X} {Q : Fin (r+1) → MvPolynomial (Fin (n+1)) k}
local notation "Base" => Proj (projGrading k r)

namespace ProjectiveGraph
variable (A : ProjectiveGraph j p Q)

def productAtlas (p : X ⟶ Spec (.of k)) (r : ℕ) : (parameterProduct p r).OpenCover where
  I₀ := Fin (r+1)
  X _ := family (Fin r) p
  f l := chartIn p l
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨product_cover p,fun l => chartIn_open p l⟩

def productMap (i : D ⟶ X) (p : X ⟶ Spec (.of k)) (r : ℕ) :
    parameterProduct (i ≫ p) r ⟶ parameterProduct p r :=
  pullback.lift (baseMap (i ≫ p) r ≫ i) (parameterMap (i ≫ p) r)
    (by rw [Category.assoc]; exact pullback.condition)

theorem product_lift [IsAffineHom j] (hi : ZeroScheme i j p Q)
    (hQ : ∀ l, (Q l).IsHomogeneous d) : Factors A.u (productMap i p r) := by
  apply factors_cover (productAtlas (i ≫ p) r)
  intro l
  obtain ⟨B⟩ := RatioChart.exists_chart (j := j) p hQ l
  obtain ⟨b,hb,hf⟩ := B.equations.exceptional (hi.reorder l)
  obtain ⟨w,_,hw,sq⟩ := A.parameter_chart l B
  refine ⟨b ≫ w,?_⟩
  change _ = chartIn (i ≫ p) l ≫ productMap i p r
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]
    change b ≫ w ≫ A.β = _ ≫ _ ≫ _
    rw [hw,hb.w,productMap,pullback.lift_fst,chartIn_base_assoc]
  · rw [Category.assoc,Category.assoc]
    change b ≫ w ≫ A.f = _ ≫ _ ≫ _
    rw [sq.w,← Category.assoc,hf,productMap,pullback.lift_snd,chartIn_parameter]

/-- Scheme-theoretic inverse image of the common zero subscheme.
The map to the parameter space is the second projection. -/
theorem exceptional [IsAffineHom j] (hi : ZeroScheme i j p Q)
    (hQ : ∀ l, (Q l).IsHomogeneous d) :
    ∃ b : parameterProduct (i ≫ p) r ⟶ A.Z,
      IsPullback b (baseMap (i ≫ p) r) A.β i ∧ b ≫ A.f = parameterMap (i ≫ p) r := by
  obtain ⟨b,hb⟩ := A.product_lift hi hQ
  have he : b ≫ A.f = parameterMap (i ≫ p) r := by
    rw [f,← Category.assoc,hb]
    exact pullback.lift_snd ..
  refine ⟨b,IsPullback.mk' (by rw [β,← Category.assoc,hb]; exact pullback.lift_fst ..) ?_ ?_,he⟩
  · intro V a c e₁ e₂
    apply pullback.hom_ext e₂
    change a ≫ parameterMap (i ≫ p) r = c ≫ parameterMap (i ≫ p) r
    rw [← he,← Category.assoc a b,← Category.assoc c b,e₁]
  · intro V a c e
    let s := pullback.lift (f := i ≫ p) (g := projectiveStructure k r) c (a ≫ A.f)
      (by rw [← Category.assoc,← e,Category.assoc,A.over_ground,Category.assoc a A.f])
    refine ⟨s,?_,pullback.lift_fst ..⟩
    rw [← cancel_mono A.u,Category.assoc,hb]
    apply pullback.hom_ext
    · change (s ≫ productMap i p r) ≫ baseMap p r = a ≫ A.β
      rw [Category.assoc,productMap,pullback.lift_fst,← Category.assoc,
        show s ≫ baseMap (i ≫ p) r = c from pullback.lift_fst ..,← e]
    · change (s ≫ productMap i p r) ≫ parameterMap p r = a ≫ A.f
      rw [Category.assoc,productMap,pullback.lift_snd]
      exact pullback.lift_snd ..

variable {K : Type} [Field K]

theorem section_through [IsAffineHom j] (hi : ZeroScheme i j p Q)
    (hQ : ∀ l, (Q l).IsHomogeneous d)
    (x : Spec (.of K) ⟶ D) {t : T ⟶ Spec (.of K)} {l : T ⟶ Base}
    (he : t ≫ x ≫ i ≫ p = l ≫ projectiveStructure k r)
    {w : Y ⟶ A.Z} {q : Y ⟶ T} (sq : IsPullback w q A.f l) :
    ∃ y : T ⟶ Y, y ≫ q = 𝟙 T ∧ y ≫ w ≫ A.β = t ≫ x ≫ i := by
  obtain ⟨b,hb,hf⟩ := A.exceptional hi hQ
  let s := pullback.lift (t ≫ x) l (f := i ≫ p) (g := projectiveStructure k r)
    (by rw [Category.assoc]; exact he)
  have hc : (s ≫ b) ≫ A.f = (𝟙 T) ≫ l := by
    rw [Category.assoc,hf,Category.id_comp]
    exact pullback.lift_snd ..
  refine ⟨sq.lift _ _ hc,sq.lift_snd ..,?_⟩
  rw [← Category.assoc,sq.lift_fst,Category.assoc,hb.w,← Category.assoc,
    show s ≫ baseMap (i ≫ p) r = t ≫ x from pullback.lift_fst ..,Category.assoc]

end ProjectiveGraph

end
end ConjectureE.GeometricCohomology
