import ConjectureE.LocalApproximation.SimpleRoots
import Mathlib.RingTheory.Unramified.LocalStructure

/-! # Lifting nearby points to an étale scheme over affine space -/

open Polynomial Filter Topology
namespace ConjectureE.LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {E : Type} [NontriviallyNormedField E] [CompleteSpace E]

variable {R S T : Type} [CommRing R] [CommRing S] [TopologicalSpace T]
    (r : T → R →+* E) (hr : ∀ b : R, Continuous fun t => r t b)

include hr in
omit [CompleteSpace E] in
theorem continuous_parameter_eval (P : R[X]) :
    Continuous (fun x : T × E => (P.map (r x.1)).eval x.2) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add,eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [map_monomial,eval_monomial]
    exact ((hr a).comp continuous_fst).mul (continuous_snd.pow n)

include hr in
theorem root_avoiding (P Q : R[X]) (t : T) (z : E)
    (hz : eval₂ (r t) z P = 0) (hne : eval₂ (r t) z P.derivative ≠ 0)
    (hu : eval₂ (r t) z Q ≠ 0) :
    ∀ᶠ u in 𝓝 t, ∃ y, eval₂ (r u) y P = 0 ∧ eval₂ (r u) y Q ≠ 0 := by
  let d := P.natDegree + 1
  let b (u : T) (i : Fin d) := (P.map (r u)).coeff i.val
  have hb : Continuous b := continuous_pi fun i => by
    simp only [b,coeff_map]
    exact hr _
  have hd (u : T) : (P.map (r u)).natDegree < d :=
    Nat.lt_succ_of_le natDegree_map_le
  obtain ⟨a,ha,ea⟩ := root_branch (P.map (r t)) (hd t) z (by rw [eval_map,hz])
    (by rw [derivative_map,eval_map]; exact hne)
  have ht := hb.tendsto t
  have hq := ((continuous_parameter_eval r hr Q).tendsto (t,z)).comp
    (tendsto_id.prodMk_nhds (ha.comp ht))
  have ne := hq.eventually_ne (b₂ := 0) (by rw [eval_map]; exact hu)
  filter_upwards [ht.eventually ea,ne] with u hu' hn
  refine ⟨a (b u),?_,?_⟩
  · rw [← eval_map,← evaluate_coeff _ (hd u)]
    exact hu'
  · rw [← eval_map]
    exact hn

variable [Algebra R S]

omit [CompleteSpace E] in
theorem standard_criterion (P : StandardEtalePresentation R S)
    (x : R →+* E) :
    (∃ y : S →+* E, y.comp (algebraMap R S) = x) ↔
      ∃ z, eval₂ x z P.f = 0 ∧ eval₂ x z P.g ≠ 0 := by
  letI := x.toAlgebra
  constructor
  · rintro ⟨y,hy⟩
    let u : S →ₐ[R] E := { y with commutes' := fun a => DFunLike.congr_fun hy a }
    obtain ⟨z,hz,hg⟩ := P.P.homEquiv (u.comp P.equivRing.symm.toAlgHom)
    rw [aeval_def] at hz hg
    exact ⟨z,hz,hg.ne_zero⟩
  · rintro ⟨z,hz,hg⟩
    have H : P.P.HasMap z := by
      rw [StandardEtalePair.HasMap,aeval_def,aeval_def]
      exact ⟨hz,isUnit_iff_ne_zero.mpr hg⟩
    let u := (P.P.lift z H).comp P.equivRing.toAlgHom
    exact ⟨u.toRingHom,u.comp_algebraMap⟩

include hr in
theorem standard_open [Algebra.IsStandardEtale R S] (t : T)
    (x : S →+* E) (hx : x.comp (algebraMap R S) = r t) :
    ∀ᶠ u in 𝓝 t, ∃ y : S →+* E, y.comp (algebraMap R S) = r u := by
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := S)
  obtain ⟨z,hz,hg⟩ := (standard_criterion P (r t)).mp ⟨x,hx⟩
  have hd : eval₂ (r t) z P.f.derivative ≠ 0 := by
    letI := (r t).toAlgebra
    have H : P.P.HasMap z := by
      rw [StandardEtalePair.HasMap,aeval_def,aeval_def]
      exact ⟨hz,isUnit_iff_ne_zero.mpr hg⟩
    have h := H.isUnit_derivative_f P.P
    rw [aeval_def] at h
    exact h.ne_zero
  exact (root_avoiding r hr P.f P.g t z hz hd hg).mono fun u => (standard_criterion P (r u)).mpr

end
end ConjectureE.LocalApproximation
