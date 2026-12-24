import ConjectureE.Hypersurface.GluedEquations
import ConjectureE.ProjectiveSpace.CoordinateTransport
import ConjectureE.Infinitesimal.EtaleTimes

/-! # Projective hypersurfaces over an arbitrary coefficient ring -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hypersurface
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "G" => projGrading k n
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

theorem eval_comp (c : R →+* A) (v : Fin (n+1) → A) (f : A →+* B) (F : Poly R) :
    f (eval₂Hom c v F) = eval₂Hom (f.comp c) (f ∘ v) F := by
  have he : f.comp (eval₂Hom c v) = eval₂Hom (f.comp c) (f ∘ v) :=
    ringHom_ext (by simp) (by simp)
  exact DFunLike.congr_fun he F

theorem eval_scale (c : R →+* A) (v w : Fin (n+1) → A) (a : A)
    (h : ∀ i, w i = a * v i) {F : Poly R} (hF : F.IsHomogeneous d) :
    eval₂Hom c w F = a ^ d * eval₂Hom c v F := by
  change eval₂ c w F = a ^ d * eval₂ c v F
  rw [eval₂_eq,eval₂_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := hF.degree_eq_sum_deg_support hs
  simp only [h,mul_pow,Finset.prod_mul_distrib,hd,Finset.prod_pow_eq_pow_sum]
  ac_rfl

/-- A closed subscheme with the given equation on every affine test
where one homogeneous coordinate is normalized to one. -/
def Cut (u : Y ⟶ X) (j : X ⟶ Proj (projGrading k n)) (p : X ⟶ Spec (.of R)) (F : Poly R) : Prop :=
  ∀ (A : Type) [CommRing A] (x : Spec (.of A) ⟶ X) (r : R →+* A) (c : k →+* A)
    (v : Fin (n+1) → A) (i : Fin (n+1)) (h : v i = 1),
    x ≫ p = sp r → x ≫ j = affinePoint c v i h → Equation u x (eval₂Hom r v F)

section Construction

variable (j : X ⟶ Proj (projGrading k n)) [IsAffineHom j]

abbrev atlas := affineAtlas (j ≫ projectiveStructure k n) j
abbrev charts := standardEquations j
abbrev chart (V : (charts j).Triv) := (atlas j).inc V.U

def canonicalTest (V : (charts j).Triv) :
    Monic.Test (atlas j) (charts j) (𝟙 X) (chart j V) where
  V := V
  r := RingHom.id _
  comm := by
    change Spec.map (𝟙 _) ≫ _ = _
    rw [Spec.map_id,Category.id_comp,Category.comp_id]

abbrev vec (V : (charts j).Triv) : Fin (n+1) → V.R := (canonicalTest j V).ratio

theorem vec_self (V : (charts j).Triv) : vec j V V.idx = 1 :=
  (canonicalTest j V).ratio_self

theorem chart_coordinates (V : (charts j).Triv) :
    ∃ c : k →+* V.R, chart j V ≫ j = affinePoint c (vec j V) V.idx (vec_self j V) :=
  test_coordinates (canonicalTest j V)

theorem vec_res {V W : (charts j).Triv} (e : V ≤ W) :
    ∃ a : V.R, IsUnit a ∧ ∀ t, Triv.restrict e (vec j W t) = a * vec j V t := by
  obtain ⟨c,hc⟩ := chart_coordinates j W
  obtain ⟨b,hb⟩ := chart_coordinates j V
  have h : sp (Triv.restrict e) ≫ chart j W = chart j V := (atlas j).restrict_triv _ e
  have eq := congrArg (· ≫ j) h
  dsimp only at eq
  rw [Category.assoc,hc,hb,sp,affinePoint_natural] at eq
  have s := affinePoint_scale eq.symm
  refine ⟨_,?_,s⟩
  apply isUnit_iff_exists_inv.mpr
  use vec j V W.idx
  exact ((s W.idx).symm.trans (by simp [vec_self]))

variable (p : X ⟶ Spec (.of R)) {F : MvPolynomial (Fin (n+1)) R}

def scalar (V : (charts j).Triv) := (Spec.preimage (chart j V ≫ p)).hom

theorem scalar_over (V : (charts j).Triv) : sp (scalar j p V) = chart j V ≫ p :=
  Spec.map_preimage _

theorem scalar_res {V W : (charts j).Triv} (e : V ≤ W) :
    (Triv.restrict e).comp (scalar j p W) = scalar j p V := by
  apply sp_inj
  rw [← sp_comp,scalar_over,scalar_over,← Category.assoc]
  exact congrArg (· ≫ p) ((atlas j).restrict_triv _ e)

def equations (hF : F.IsHomogeneous d) : ChartEquations (charts j) where
  r V := eval₂Hom (scalar j p V) (vec j V) F
  compat {V W} e := by
    obtain ⟨a,ha,h⟩ := vec_res j e
    refine ⟨a^d,ha.pow _,?_⟩
    rw [eval_comp,scalar_res]
    exact eval_scale _ _ _ a h hF

theorem factor_chart {x : Spec (.of A) ⟶ X} {c : k →+* A}
    {v : Fin (n+1) → A} {i : Fin (n+1)} {h : v i = 1}
    (hx : x ≫ j = affinePoint c v i h) :
    ∃ r : ((charts j).full i).R →+* A, sp r ≫ chart j ((charts j).full i) = x := by
  refine Infinitesimal.factor_spec (chart j ((charts j).full i)) x ?_
  change Set.range x ⊆ Set.range (affine_chart j (linearChart (standardForm k i) j)).fromSpec
  rw [IsAffineOpen.range_fromSpec]
  rintro _ ⟨z,rfl⟩
  change z ∈ (x ≫ j) ⁻¹ᵁ Proj.basicOpen G (MvPolynomial.X i)
  rw [hx,affinePoint_preimage,h,PrimeSpectrum.basicOpen_one]
  trivial

theorem exists_cut (hF : F.IsHomogeneous d) :
    ∃ (Y : Scheme.{0}) (u : Y ⟶ X), IsClosedImmersion u ∧ Cut u j p F := by
  let E := equations j p hF
  let hA : (atlas j).Covers (charts j) := standard_covers _ _
  refine ⟨_,E.inclusion (atlas j) hA,inferInstance,?_⟩
  intro A _ x r c v i hi hx he
  let V := (charts j).full i
  obtain ⟨g,hg⟩ := factor_chart j he
  obtain ⟨b,hb⟩ := chart_coordinates j V
  have eq : sp g ≫ chart j V ≫ j = affinePoint c v i hi := by
    rw [← Category.assoc,hg,he]
  rw [hb,sp,affinePoint_natural] at eq
  have hv : g ∘ vec j V = v := affinePoint_injective eq
  have hr : g.comp (scalar j p V) = r := by
    apply sp_inj
    rw [← sp_comp,scalar_over,← Category.assoc,hg,hx]
  have H := (E.equation (atlas j) hA V).restrict g
  change Equation _ (sp g ≫ chart j V) (g (eval₂Hom (scalar j p V) (vec j V) F)) at H
  rw [hg,eval_comp,hv,hr] at H
  exact H

end Construction

end
end ConjectureE.Hypersurface
