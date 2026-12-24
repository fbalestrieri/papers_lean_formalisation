import ConjectureE.GeometricCohomology.Jets.SingularCech
import Mathlib.Analysis.Complex.CoveringMap

/-! # Potentials on a logarithmic half-plane -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision Lefschetz
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

variable {K : Type} [CommRing K] {n : ℕ} {X Y Z : TopCat.{0}}
    {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

open Weak Support Jet
variable {r : ℝ}

theorem periodic_potential [PathConnectedSpace X] {c : SC X (ZMod n) 1}
    {u : X → ZMod n} (hu : Potential c u) (p : X ⟶ X) (hp : cut p (ZMod n) 1 c = c)
    (x : X) : u ((p^[n]) x) = u x := by
  have H := hu.pull p
  rw [hp] at H
  have h (m : ℕ) : u ((p^[m]) x) - u x = m • (u (p x) - u x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',succ_nsmul,← ih,add_comm]
      rw [← sub_add_sub_cancel (u (p _)) (u ((p^[m]) x)) (u x)]
      exact congrArg (· + _) (H.diff hu _ x)
  apply sub_eq_zero.mp
  rw [h,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

def punctured (r : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < r}

def half (r : ℝ) : Set ℂ := Complex.exp ⁻¹' punctured r

theorem half_contractible (hr : 0 < r) : ContractibleSpace (half r) := by
  have he : half r = {z | z.re < Real.log r} := by
    ext z
    change (Complex.exp z ≠ 0 ∧ ‖Complex.exp z‖ < r) ↔ _
    rw [and_iff_right (Complex.exp_ne_zero z),Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hr).symm
  rw [he]
  refine (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear (Real.log r)).contractibleSpace ?_
  exact ⟨↑(Real.log r - 1),by
    change (↑(Real.log r - 1) : ℂ).re < _
    rw [Complex.ofReal_re]; linarith⟩

def exponential (r : ℝ) : space (half r) ⟶ space (punctured r) :=
  TopCat.ofHom ⟨(punctured r).restrictPreimage Complex.exp,
    (Complex.continuous_exp.comp continuous_subtype_val).subtype_mk _⟩

theorem deck_period (hr : 0 < r) {c : SC (space (punctured r)) (ZMod n) 1}
    {u : half r → ZMod n} (hu : Potential (cut (exponential r) (ZMod n) 1 c) u)
    (x y : half r) (a : ℂ) (ha : Complex.exp a = 1) (he : y.val = x.val + n • a) :
    u y = u x := by
  haveI := half_contractible hr
  have h (z : half r) : Complex.exp (z.val + a) = Complex.exp z.val :=
    (Complex.exp_add _ _).trans (by rw [ha,mul_one])
  let p : space (half r) ⟶ space (half r) := TopCat.ofHom
    ⟨fun z => ⟨z.val + a,by change Complex.exp (z.val + a) ∈ punctured r;rw [h];exact z.property⟩,
      continuous_induced_rng.2 (continuous_subtype_val.add continuous_const)⟩
  have hp : p ≫ exponential r = exponential r := by
    ext z
    exact h z
  have hv (m : ℕ) : ((p^[m]) x).val = x.val + m • a := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',succ_nsmul,← add_assoc,← ih]
      rfl
  have hy : y = (p^[n]) x := Subtype.ext (he.trans (hv n).symm)
  rw [hy]
  exact periodic_potential hu p (by rw [← cut_comp,hp]) x

theorem descended_potential {c : SC X K 1} {u : Y → K} {f : Y ⟶ X}
    (hf : IsCoveringMap f) (hs : Function.Surjective f)
    (hu : Potential (cut f K 1 c) u) (h : ∀ a b, f a = f b → u a = u b) :
    ∃ v, Potential c v := by
  obtain ⟨s,h'⟩ := hs.hasRightInverse
  have he : (u ∘ s) ∘ f = u := funext (fun z => h _ _ (h' _))
  refine ⟨u ∘ s,Descent.injective_cut hf hs ?_⟩
  rw [cut_deriv,cut_values,he]
  exact hu

def rootsAbove (r : ℝ) (n : ℕ) : Set ℂ := {z | z ^ n ∈ punctured r}

def powerMap (r : ℝ) (n : ℕ) : space (rootsAbove r n) ⟶ space (punctured r) :=
  TopCat.ofHom ⟨fun z => ⟨z.val ^ n,z.property⟩,(continuous_subtype_val.pow n).subtype_mk _⟩

def expAbove (r : ℝ) (n : ℕ) :
    space (Complex.exp ⁻¹' rootsAbove r n) ⟶ space (rootsAbove r n) :=
  TopCat.ofHom ⟨(rootsAbove r n).restrictPreimage Complex.exp,
    (Complex.continuous_exp.comp continuous_subtype_val).subtype_mk _⟩

theorem exp_onto (r : ℝ) (hn : 0 < n) :
    IsCoveringMap (expAbove r n) ∧ Function.Surjective (expAbove r n) := by
  have h (z : ℂ) (hz : z ∈ rootsAbove r n) : z ≠ 0 := fun he =>
    hz.1 (by rw [he,zero_pow hn.ne'])
  have hf : IsCoveringMapOn Complex.exp (rootsAbove r n) :=
    fun z hz => Complex.isCoveringMapOn_exp z (h z hz)
  refine ⟨hf.isCoveringMap_restrictPreimage,?_⟩
  intro z
  have he := Complex.exp_log (h _ z.property)
  exact ⟨⟨Complex.log z.val,by rw [Set.mem_preimage,he];exact z.property⟩,Subtype.ext he⟩

def scaleLog (r : ℝ) (n : ℕ) :
    space (Complex.exp ⁻¹' rootsAbove r n) ⟶ space (half r) :=
  TopCat.ofHom ⟨fun z => ⟨n • z.val,by
    change Complex.exp (n • z.val) ∈ punctured r
    rw [Complex.exp_nsmul]; exact z.property⟩,
    (continuous_const.smul continuous_subtype_val).subtype_mk _⟩

theorem power_zero (hr : 0 < r) (hn : 0 < n) (a : Singular (space (punctured r)) (ZMod n) 1) :
    restrict (powerMap r n) (ZMod n) 1 a = 0 := by
  obtain ⟨x,rfl⟩ := (boundaries _ _ _).mkQ_surjective a
  haveI := half_contractible hr
  obtain ⟨u,hu⟩ := potential (cut_closed (exponential r) (show deriv x.val = 0 from x.property))
    (contractible_zero (space (half r)) _ 0)
  have he : scaleLog r n ≫ exponential r = expAbove r n ≫ powerMap r n := by
    ext z
    exact Complex.exp_nsmul _ _
  have hv := hu.pull (scaleLog r n)
  rw [← cut_comp,he,cut_comp] at hv
  obtain ⟨hf,hs⟩ := exp_onto r hn
  have h (z w : space (Complex.exp ⁻¹' rootsAbove r n)) (hw : expAbove r n z = expAbove r n w) :
      u (scaleLog r n z) = u (scaleLog r n w) := by
    have H : Complex.exp z.val = Complex.exp w.val := congrArg Subtype.val hw
    refine deck_period hr hu _ _ (z.val - w.val) (Complex.exp_eq_exp_iff_exp_sub_eq_one.mp H) ?_
    change n • z.val = n • w.val + n • (z.val - w.val)
    rw [smul_sub,add_sub_cancel]
  obtain ⟨v,hv'⟩ := descended_potential hf hs hv h
  exact (cls_zero (cycleMap (Node.Cohomology.push (powerMap r n)) (RingHom.id _) 1 x)).mpr
    ⟨values v,hv'⟩

end
end ConjectureE.ComparisonTheory.Curve
