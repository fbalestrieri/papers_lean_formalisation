import ConjectureE.BrauerGeometry.TraceRationalDomain

/-! # Detecting algebraic units by their holomorphic values -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Picard
open Infinitesimal SheafLift SheafLift.Purity TopologicalSpace ChowFiniteOrder Divisor
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 890000
set_option maxRecDepth 3500

variable {X Y S T V U : Scheme.{0}} {k K F L σ : Type} [Field k] [Field K] [Field F] [Field L]

open ConjectureEGeometry.ComplexPoints ConjectureEGeometry.AuxiliaryTopology
open GeometricCohomology GeometricCohomology.Jet.Analytification Lefschetz.Cartan Lefschetz.Analytic
open Topology Filter Hypersurface
open Pic.Frame

variable {p : X ⟶ Spec CField} {z : Pic.Rep X} {A B : Pic.Frame z}

open AuxiliaryProduct ProjectiveSpace GeometricCohomology.Adjunction
open MvPolynomial hiding support
attribute [local instance] MvPolynomial.gradedAlgebra

variable [IsIntegral X] {m n d r : ℕ} {j : X ⟶ Proj (projGrading ℂ n)}
    {hj : j ≫ projectiveStructure ℂ n = p}
local notation "η" => genericPoint X
local notation "Idx" => Fin (n+1)
local notation "Poly" => MvPolynomial Idx ℂ
variable {l a : Fin (n+1)}

omit [IsIntegral X] in
theorem stalk_fraction {t : X} (s : Coords j t a) (c : X.presheaf.stalk t) :
    ∃ (d : ℕ) (D C : Poly), 0 < d ∧ D.IsHomogeneous d ∧ C.IsHomogeneous d ∧
      IsUnit (s.ev D) ∧ s.ev C = c * s.ev D := by
  obtain ⟨U,V,hV,h⟩ := s.fractions c
  obtain ⟨u,F,hF,e⟩ := homogeneous_at s U
  obtain ⟨v,G,hG,g⟩ := homogeneous_at s V
  obtain ⟨P,hP,hp⟩ := pivot_power s (v+1)
  obtain ⟨Q,hQ,hq⟩ := pivot_power s (u+1)
  refine ⟨u+v+1,Q*G,F*P,by omega,?_,?_,?_,?_⟩
  · rw [show u+v+1 = u+1+v by omega]
    exact hQ.mul hG
  · rw [Nat.add_assoc]
    exact hF.mul hP
  · rw [map_mul,hq,g,one_mul]; exact hV
  rw [map_mul,map_mul,hq,hp,e,g,one_mul,mul_one]
  exact h

omit [IsIntegral X] in
theorem stalk_coords [IsClosedImmersion j] [LocallyOfFiniteType p]
    (hj : j ≫ projectiveStructure ℂ n = p) (t : X) :
    ∃ a : Idx, Nonempty (Coords j t a) := by
  obtain ⟨g,hg,h⟩ := Jet.point_in p (isClosed_closure (s := ({t} : Set X))).isLocallyClosed
    ⟨t,subset_closure (Set.mem_singleton _)⟩
  let x : Pt p := ⟨g,hg⟩
  obtain ⟨a,ha⟩ := patch_cover hj x
  have e : t ⤳ support x := specializes_iff_mem_closure.mpr h
  exact ⟨a,Coords.exists_coords (e.mem_open ((Proj.basicOpen _ _).isOpen.preimage j.continuous)
    (in_patch ha))⟩

omit [IsIntegral X] in
theorem test_nonunit [LocallyOfFiniteType p] (hj : j ≫ projectiveStructure ℂ n = p)
    {t : X} (s : Coords j t a) {V : Set X} (ho : IsOpen V) (ht : t ∈ V)
    {D C : Poly} (hd : 0 < d) (hD : D.IsHomogeneous d) (hC : C.IsHomogeneous d)
    (h : IsUnit (s.ev D)) (hn : ¬ IsUnit (s.ev C)) :
    ∃ (b : Idx) (x : Pt p), support x ∈ V ∧ x ∈ patch hj b ∧
      value hj b D x ≠ 0 ∧ value hj b C x = 0 := by
  let U (F : Poly) := j ⁻¹' (Proj.basicOpen (projGrading ℂ n) F : Set _)
  have he (F : Poly) : IsOpen (U F) := (Proj.basicOpen _ _).isOpen.preimage j.continuous
  obtain ⟨g,hg,hg',hg''⟩ := Jet.point_in p ((ho.inter (he D)).isLocallyClosed.inter
    (he C).isClosed_compl.isLocallyClosed)
      ⟨t,⟨ht,(s.mem hd hD).mpr h⟩,fun e => hn ((s.mem hd hC).mp e)⟩
  let x : Pt p := ⟨g,hg⟩
  obtain ⟨b,hb⟩ := patch_cover hj x
  exact ⟨b,x,hg'.1,hb,(value_ne_iff hb hd hD).mpr hg'.2,
    not_ne_iff.mp fun e => hg'' ((value_ne_iff hb hd hC).mp e)⟩

variable [IsClosedImmersion j] [LocallyOfFiniteType p] [PreconnectedSpace (Pt p)]

/-- A rational formula on a holomorphic graph remains valid after
cancelling any common factors, including at a zero of the old denominator. -/
theorem cancel_formula (m : ℕ) [SmoothOfRelativeDimension m p]
    (s : Coords j η l) {D C R T : Poly}
    (hD : D.IsHomogeneous d) (hC : C.IsHomogeneous d)
    (hR : R.IsHomogeneous r) (hT : T.IsHomogeneous r)
    (hd : s.ev D ≠ 0) (e : s.ev D * s.ev T = s.ev C * s.ev R)
    {f : Pt p → ℂ} {W : Set (Pt p)} (ho : IsOpen W)
    (hf : ∀ x ∈ W, ContinuousAt f x)
    (he : ∀ b x, x ∈ W → x ∈ patch hj b → value hj b D x * f x = value hj b C x)
    {x : Pt p} (hw : x ∈ W) (hx : x ∈ patch hj a) :
    value hj a R x * f x = value hj a T x := by
  let G := D * T - C * R
  have hG : G.IsHomogeneous (d+r) := (hD.mul hT).sub (hC.mul hR)
  have hg : s.ev G = 0 := by unfold G; rw [map_sub,map_mul,map_mul,sub_eq_zero,e]
  have h (y : Pt p) (hy : y ∈ patch hj a) :
      value hj a D y * value hj a T y = value hj a C y * value hj a R y := by
    have hz : value hj a G y = 0 := by
      by_contra hn
      exact generic_nonzero (hj := hj) s hG ⟨_,_,hy,hn⟩ hg
    unfold G Lefschetz.Analytic.value at hz
    rw [map_sub,map_mul,map_mul,sub_eq_zero] at hz
    exact hz
  have hc := (((value_hol hj a R x hx).cont.mul (hf x hw)).sub (value_hol hj a T x hx).cont)
  apply sub_eq_zero.mp
  by_contra hne
  obtain ⟨y,hy,hw',hx',hz⟩ := ((fresh_value m hD (nonzero_generic hj s hD hd) hx).and_eventually
    ((ho.eventually_mem hw).and (((patch_open hj a).eventually_mem hx).and
    (hc.eventually_ne hne)))).exists
  apply hz
  apply sub_eq_zero.mpr
  apply mul_left_cancel₀ hy
  rw [h _ hx',← he _ y hw' hx',Pi.mul_apply,mul_comm (value hj a R y),mul_assoc]

theorem formula_unit (m : ℕ) [SmoothOfRelativeDimension m p]
    (s : Coords j η l) {D C : Poly} (hD : D.IsHomogeneous d) (hC : C.IsHomogeneous d)
    (hd : s.ev D ≠ 0) {u : X.functionFieldˣ} (hu : s.ev C = s.ev D * u.val)
    {V : Set X} (ho : IsOpen V) {t : X} (ht : t ∈ V)
    {f : Pt p → ℂ} (hf : ∀ x : Pt p, support x ∈ V → ContinuousAt f x)
    (hn : ∀ x : Pt p, support x ∈ V → f x ≠ 0)
    (he : ∀ b x, support x ∈ V → x ∈ patch hj b → value hj b D x * f x = value hj b C x)
    (hc : IsLocalization.IsInteger (X.presheaf.stalk t) u.val) : u ∈ Regular t := by
  obtain ⟨c,hc⟩ := hc
  suffices IsUnit c from ⟨this.unit,Units.ext hc⟩
  obtain ⟨b,⟨w⟩⟩ := stalk_coords hj t
  obtain ⟨r,R,T,hr,hR,hT,h,eq⟩ := stalk_fraction w c
  obtain ⟨v⟩ := Coords.exists_coords (j := j) (x := η) (i := b)
    (show j η ∈ Proj.basicOpen _ (MvPolynomial.X b) from
      ((genericPoint_spec X).specializes (Set.mem_univ t)).mem_open
        ((Proj.basicOpen _ _).isOpen.preimage j.continuous)
        ((w.mem Nat.zero_lt_one (isHomogeneous_X _ _)).mpr (by simp [Coords.ev,w.pivot])))
  have ew : v.ev T = u.val * v.ev R := by
    rw [← generic_eval v w T,eq,map_mul,hc,generic_eval v w]
  have es : s.ev D * s.ev T = s.ev C * s.ev R := by
    rw [hu,v.scale_ev s hT,v.scale_ev s hR,ew]
    ring
  by_contra hn'
  have hnT : ¬ IsUnit (w.ev T) := fun hu => hn' (isUnit_of_mul_isUnit_left (eq ▸ hu))
  obtain ⟨a,x,hx,hx',h₁,h₂⟩ := test_nonunit hj w ho ht hr hR hT h hnT
  exact mul_ne_zero h₁ (hn x hx)
    ((cancel_formula m s hD hC hR hT hd es (ho.preimage (continuous_support p)) hf he hx hx').trans h₂)

/-- Both regularity and invertibility are tested in the valuation ring
at the prime divisor, by comparing at a complex specialization. -/
theorem prime_unit (m : ℕ) [SmoothOfRelativeDimension m p]
    (s : Coords j η l) {D C : Poly} (hD : D.IsHomogeneous d) (hC : C.IsHomogeneous d)
    (hd : s.ev D ≠ 0) {u : X.functionFieldˣ} (hu : s.ev C = s.ev D * u.val)
    {V : Set X} (ho : IsOpen V) {t : X} [UniqueFactorizationMonoid (X.presheaf.stalk t)]
    (ht : t ∈ V) (ht' : CodimOne t)
    {f : Pt p → ℂ} (hf : ∀ x : Pt p, support x ∈ V → ContinuousAt f x)
    (hn : ∀ x : Pt p, support x ∈ V → f x ≠ 0)
    (he : ∀ b x, support x ∈ V → x ∈ patch hj b → value hj b D x * f x = value hj b C x) :
    u ∈ Regular t := by
  haveI := Trace.stalk_valuation ht'
  rcases ValuationRing.isInteger_or_isInteger (X.presheaf.stalk t) u.val with h|h
  · exact formula_unit m s hD hC hd hu ho ht hf hn he h
  have hc : s.ev C ≠ 0 := by rw [hu]; exact mul_ne_zero hd u.ne_zero
  have he' : s.ev D = s.ev C * (u⁻¹).val := by
    rw [hu,Units.val_inv_eq_inv_val,mul_inv_cancel_right₀ u.ne_zero]
  rw [← Units.val_inv_eq_inv_val] at h
  apply (Regular t).inv_mem_iff.mp
  refine formula_unit (hj := hj) m s hC hD hc he' ho ht (f := fun x => (f x)⁻¹)
    (fun x hx => (hf x hx).inv₀ (hn x hx)) (fun x hx => inv_ne_zero (hn x hx)) ?_ h
  intro b x hx hy
  rw [← he _ _ hx hy,mul_inv_cancel_right₀ (hn x hx)]

end
end ConjectureE.BrauerGeometry.Picard
