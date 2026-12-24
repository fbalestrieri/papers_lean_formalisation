import ConjectureE.GeometricCohomology.Restriction.SectionAlgebraicity
import ConjectureE.GeometricCohomology.Restriction.Continuation

/-! # A rational equation for a high section with finite holonomy -/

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

def Roots (L : Line (arcs p) ι) (e : ℕ) : Prop :=
  ∀ i j x, x ∈ L.U i → x ∈ L.U j → L.g i j x ^ e = 1

abbrev Twisted (L : Line (arcs p) ι) (k : ℕ) :=
  ((projectiveTwist hj L).level k).sections

def Nonvanishing (P : Poly) : Prop :=
  ∃ a x, x ∈ patch hj a ∧ value hj a P x ≠ 0

/-- Homogeneous numerator and denominator for the e-th power of a twisted section. -/
structure Equation (L : Line (arcs p) ι) (e : ℕ) where
  k : ℕ
  s : Twisted hj L k
  d : ℕ
  P : Poly
  Q : Poly
  hP : P.IsHomogeneous d
  hQ : Q.IsHomogeneous (d + k * e)
  nonzeroP : Nonvanishing hj P
  nonzeroQ : Nonvanishing hj Q
  eq : ∀ i a x, x ∈ L.U i → x ∈ patch hj a → value hj a P x * s.val (i,a) x ^ e =
    value hj a Q x

variable {hj} {L : Line (arcs p) ι} {e : ℕ}

theorem power_scale (h : Roots L e) (s : Twisted hj L k) {i j : ι} {x : Pt p}
    (hi : x ∈ L.U i) (hj' : x ∈ L.U j) (hl : x ∈ patch hj l) (ht : x ∈ patch hj t) :
    s.val (i,l) x ^ e = ratio hj l t x ^ (k*e) * s.val (j,t) x ^ e := by
  rw [s.2.2.2 (i,l) (j,t) x ⟨hi,hl⟩ ⟨hj',ht⟩]
  change (L.g i j x * ratio hj l t x ^ k * _) ^ e = _
  rw [mul_pow,mul_pow,h i j x hi hj',one_mul,pow_mul]

theorem descend_power (h : Roots L e) (s : Twisted hj L k) :
    ∃ t : LocalSections hj (k*e), ∀ i a x, x ∈ L.U i → x ∈ patch hj a →
      t.val a x = s.val (i,a) x ^ e := by
  choose i hi using L.covered
  let f (a : Idx) x := s.val (i x,a) x ^ e
  have he (j : ι) (a : Idx) (x) (hj' : x ∈ L.U j) (ha : x ∈ patch hj a) :
      f a x = s.val (j,a) x ^ e := by
    simpa only [ratio_self,one_pow,one_mul] using power_scale h s (hi x) hj' ha ha
  have hf (a : Idx) : Hol (arcs p) (f a) (patch hj a) := by
    intro x hx
    refine ((s.2.1 (i x,a) x ⟨hi _,hx⟩).pow e).congr ?_
    filter_upwards [(L.opened _).mem_nhds (hi x),(patch_open hj _).mem_nhds hx] with y hy ha
    exact (he _ _ y hy ha).symm
  have hg (a b : Idx) (x) (ha : x ∈ patch hj a) (hb : x ∈ patch hj b) :
      f a x = ratio hj a b x ^ (k*e) * f b x := power_scale h s (hi x) (hi x) ha hb
  refine ⟨(twisting hj (k*e)).makeSection f hf hg,fun j a x hj' ha => ?_⟩
  exact (Set.indicator_of_mem ha _).trans (he j a x hj' ha)

theorem fresh_value [PreconnectedSpace (Pt p)] (m : ℕ) [SmoothOfRelativeDimension m p]
    (hF : F.IsHomogeneous d) (hn : Nonvanishing hj F) {x : Pt p} (hx : x ∈ patch hj l) :
    ∃ᶠ y in 𝓝 x, value hj l F y ≠ 0 := by
  obtain ⟨a,y,hy,hn⟩ := hn
  have hs : polySection hj hF ≠ 0 := by
    intro he
    rw [← polySection_apply hF hy,he] at hn
    exact hn rfl
  have hf := Line.fresh (modelled _ m) hs (i := l) hx
  refine (hf.and_eventually ((patch_open hj l).eventually_mem hx)).mono fun z h => ?_
  simpa only [polySection_apply hF h.2] using h.1

theorem equation (hj : j ≫ projectiveStructure ℂ n = p) (m : ℕ)
    [SmoothOfRelativeDimension m p] [IsClosedImmersion j] [IsProper p] [Nonempty X]
    [PreconnectedSpace (Pt p)] (h : Roots L e) :
    Nonempty (Equation hj L e) := by
  obtain ⟨k,s,i,l,x,hi,hl,hs⟩ := (high_sections hj m L).exists
  obtain ⟨t,ht⟩ := descend_power h s
  obtain ⟨d,P,Q,hP,hQ,hn,he⟩ := algebraic hj m t
  have he' i l y (hi : y ∈ L.U i) (hl : y ∈ patch hj l) : value hj l P y * s.val (i,l) y ^ e = value hj l Q y := by
    rw [← ht _ _ _ hi hl,he _ _ hl]
  refine ⟨k,s,d,P,Q,hP,hQ,hn,?_,he'⟩
  have hf := fresh_value m hP hn hl
  have ho : IsOpen (L.U i ∩ patch hj l) := (L.opened _).inter (patch_open hj l)
  have hc := (s.2.1 (i,l) x ⟨hi,hl⟩).cont.eventually_ne hs
  obtain ⟨y,hp,hy,hi,hl⟩ := (hf.and_eventually (hc.and (ho.eventually_mem ⟨hi,hl⟩))).exists
  exact ⟨l,y,hl,by rw [← he' _ _ _ hi hl]; exact mul_ne_zero hp (pow_ne_zero _ hy)⟩
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
