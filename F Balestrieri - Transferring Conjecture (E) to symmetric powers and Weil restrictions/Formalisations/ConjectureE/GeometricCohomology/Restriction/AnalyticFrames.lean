import ConjectureE.GeometricCohomology.Restriction.SchemeArcs

/-! # Projective frames on the analytic space -/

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
variable (hj : j ≫ projectiveStructure ℂ n = p) {l t : Fin (n+1)}

def patch (l : Idx) : Set (Pt p) :=
  overMap j hj ⁻¹' (parameterHomeo l).target

def ratio (l t : Idx) (x : Pt p) : ℂ :=
  GeometricCohomology.coordinates l ((parameterHomeo l).symm (overMap j hj x)) t

def value (l : Idx) (F : MvPolynomial Idx ℂ) (x : Pt p) : ℂ :=
  MvPolynomial.eval (fun b => ratio hj l b x) F

theorem patch_open (l : Idx) : IsOpen (patch hj l) :=
  (parameterHomeo l).open_target.preimage (overMap_continuous j hj)

theorem patch_cover (x : Pt p) : ∃ l : Idx, x ∈ patch hj l := by
  obtain ⟨l,y,hy⟩ := Jet.Analytification.parameter_cover (overMap j hj x)
  refine ⟨l,?_⟩
  change overMap j hj x ∈ (parameterHomeo l).target
  rw [← hy]
  exact (parameterHomeo l).map_source (show y ∈ _ by rw [parameter_source]; simp)

theorem ratio_self (l : Idx) (x : Pt p) : ratio hj l l x = 1 := coordinates_self ..

theorem ratio_hol (l t : Idx) : Hol (arcs p) (ratio hj l t) (patch hj l) := by
  intro x hx
  have hc := (arcs_chart (parameter_analytic l)).backward _ hx
  have h := hc.comp ((arrow j hj).hol x)
  refine Fin.succAboveCases l ?_ (fun a => ?_) t
  · exact (holAt_const 1).congr (Eventually.of_forall fun y => (ratio_self _ _ y).symm)
  have he : HolAt (eucl (Vec n)) (fun v => v a)
      ((parameterHomeo l).symm (overMap j hj x)) := mapAt_analytic
    ((ContinuousLinearMap.proj a : Vec n →L[ℂ] ℂ).analyticAt _)
  exact (MapAt.comp (f := (parameterHomeo l).symm ∘ overMap j hj) he h).congr
    (Eventually.of_forall fun y => (coordinates_other l _ a).symm)

theorem value_hol (l : Idx) (F : MvPolynomial Idx ℂ) :
    Hol (arcs p) (value hj l F) (patch hj l) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    unfold value
    simp only [MvPolynomial.eval_C]
    exact hol_const _
  | add F G h k =>
    unfold value
    simp only [map_add]
    exact h.add k
  | mul_X F b h =>
    unfold value
    simp only [map_mul,MvPolynomial.eval_X]
    exact h.mul (ratio_hol hj l b)

variable {hj}

theorem ratio_point {x : Pt p} (h : x ∈ patch hj l) :
    morphism x ≫ j = affinePoint (RingHom.id ℂ) (fun b => ratio hj l b x)
      l (ratio_self _ _ _) := by
  have he := (parameterHomeo l).right_inv h
  exact (congrArg morphism he.symm).trans (parameter_coordinates _ _)

theorem ratio_scale {x : Pt p} (hl : x ∈ patch hj l) (ht : x ∈ patch hj t) (b : Idx) :
    ratio hj l b x = ratio hj l t x * ratio hj t b x :=
  affinePoint_scale ((ratio_point ht).symm.trans (ratio_point hl)) _

theorem value_scale {x : Pt p} (hl : x ∈ patch hj l) (ht : x ∈ patch hj t)
    (hF : F.IsHomogeneous d) :
    value hj l F x = ratio hj l t x ^ d * value hj t F x :=
  eval_scale (RingHom.id ℂ) _ _ _ (ratio_scale hl ht) hF

theorem value_cut (H : Cut i j p F) {x : Pt p} (h : x ∈ patch hj l) :
    value hj l F x = 0 ↔ x ∈ Set.range (overMap i (show i ≫ p = i ≫ p from rfl)) := by
  rw [overMap_range]
  exact (H ℂ (morphism x) _ _ _ l (ratio_self _ _ _) (pt_over x) (ratio_point h)).factors.symm

structure Frames (hj : j ≫ projectiveStructure ℂ n = p) (L : Twist (arcs p) ι)
    (b : ι → Idx) : Prop where
  inside : ∀ a, L.U a ⊆ patch hj (b a)
  coeff : ∀ a c x, x ∈ L.U a → x ∈ L.U c → L.h a c x = ratio hj (b a) (b c) x

theorem Frames.refine {L : Twist (arcs p) ι} {b : ι → Idx} (h : Frames hj L b)
    {J : Type} (R : Refinement L.U J) :
    Frames hj (L.refineTo R) (b ∘ R.u) :=
  ⟨fun a => (R.inside a).trans (h.inside _),
    fun _ _ _ ha hc => h.coeff _ _ _ (R.inside _ ha) (R.inside _ hc)⟩

theorem Frames.pull {L : Twist (arcs p) ι} {b : ι → Idx} (h : Frames hj L b)
    (i : Y ⟶ X) :
    Frames (show (i ≫ j) ≫ projectiveStructure ℂ n = i ≫ p by rw [Category.assoc,hj])
      (L.pull (arrow i rfl)) b := by
  let hi : (i ≫ j) ≫ projectiveStructure ℂ n = i ≫ p := by rw [Category.assoc,hj]
  have e (y : Pt (i ≫ p)) :
      overMap (i ≫ j) hi y = overMap j hj (overMap i rfl y) :=
    Subtype.ext (Category.assoc ..).symm
  constructor
  · intro a y hy
    change overMap (i ≫ j) hi y ∈ (parameterHomeo _).target
    rw [e]
    exact h.inside _ hy
  intro a c y ha hc
  change L.h a c (overMap i rfl y) = ratio hi (b a) (b c) y
  rw [h.coeff _ _ (overMap i rfl y) ha hc,ratio,ratio,e]
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
