import Transfer.Archimedean
import Transfer.PrimaryPairing
import Transfer.Representatives

/-! # Degree-one approximation from (E) with primary orthogonality (Lemma 3.5) -/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of F)) [IsProper p]

def PrimaryOrthogonal (P : Finset ℕ) (t : Points p) : Prop :=
  ∀ b : Br X, Primary P b → completedBrauerManin p (residues (targets p t)) b = 0

/-- Turn primary orthogonality into full orthogonality by adding a
multiple of a family of degree zero. -/
theorem correct_primary [Nonempty X] [Finite (ModuloConstants p)]
    (c : CH0 p) (D : ℕ+) (hc : CH0.degree p c = D.val) (N : ℕ+)
    (P : Finset ℕ) (primes : ∀ l : ℕ, Nat.Prime l → l ∣ N.val * D.val → l ∈ P)
    (t : Points p) (ht : PrimaryOrthogonal p P t) :
    ∃ z ∈ ordinaryKernel p, (∀ v, (degrees p).Lifts v (z v) 1) ∧
      ∀ v, ModN.mkQ N.val (z v) = ModN.mkQ N.val (targets p t v) := by
  let x := targets p t
  let f := completedBrauerManin p (residues x)
  have hcst : ∀ b ∈ Br₀ p, f b = 0 :=
    (lemma_2_2 p _).mpr ((degrees p).commonHat_residues
      ⟨1,fun v => (targets_lifts p t v).1,fun v => (targets_lifts p t v).2⟩)
  haveI : Finite (Br X ⧸ Br₀ p) := inferInstanceAs (Finite (ModuloConstants p))
  obtain ⟨e,_,bound⟩ := even_bound Brauer.torsion (Br₀ p)
  have reps (b : Br X) : ∃ r, f b = f r ∧ e.val • r = 0 := by
    obtain ⟨r,h,h'⟩ := bound b
    exact ⟨r,sub_eq_zero.mp ((map_sub f b r).symm.trans (hcst _ h)),h'⟩
  obtain ⟨k,hk⟩ := primary_multiplier f (P := P) ht e.pos reps (Nat.mul_pos N.pos D.pos) primes
  let m := N.val * D.val * k
  let a := (N.val*k) • c
  have ha : CH0.degree p a = (m : ℤ) := by
    unfold m a
    rw [map_nsmul,hc,nsmul_eq_mul,← Nat.cast_mul,mul_right_comm]
  refine ⟨x - m • x + allLoc p a,?_,?_,?_⟩
  · apply (ordinaryKernel p).add_mem _ (kernel_diagonal p local_line (canonical F)
      (finite_evaluation p) (field_sequence p) a)
    apply (mem_orthogonal_iff (completedBrauerManin p) _).mpr
    rw [map_sub,map_nsmul,map_sub,map_nsmul]
    exact sub_eq_zero.mpr (AddMonoidHom.ext hk)
  · intro v
    have H := targets_lifts p t v
    have Hm : (degrees p).Lifts v (m • x v) m := by
      constructor
      · intro hv
        rw [map_nsmul,show (degrees p).deg v hv (x v) = 1 from H.1 hv,nsmul_eq_mul,mul_one]
      · intro hv
        rw [map_nsmul,show (degrees p).parity v hv (x v) = _ from H.2 hv,
          ← map_nsmul,nsmul_eq_mul,mul_one]
    have h := lifts_add p v (lifts_sub p v H Hm) (localization_lifts p a v)
    rw [ha,sub_add_cancel] at h
    exact h
  · intro v
    have hm : N.val ∣ m := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    change ModN.mkQ N.val (x v - m • x v + localization p v ((N.val*k) • c)) =
      ModN.mkQ N.val (x v)
    rw [map_add,map_sub,map_nsmul,smul_mod_zero hm,sub_zero,map_nsmul,map_nsmul,
      smul_mod_zero (dvd_mul_right N.val k),add_zero]

/-- From a lift of a degree-one family, choose an ordinary global class
of degree exactly one. A positive reference class controls the correction. -/
theorem approximate_one (hE : ConjectureEExact p)
    (c : CH0 p) (D : ℕ+) (hc : CH0.degree p c = D.val) (N : ℕ+)
    (z : ∀ v, Local p v) (hz : z ∈ ordinaryKernel p)
    (hd : ∀ v, (degrees p).Lifts v (z v) 1) :
    ∃ a : CH0 p, CH0.degree p a = 1 ∧
      ∀ v, ModN.mkQ N.val (localization p v a) = ModN.mkQ N.val (z v) := by
  obtain ⟨u,hu⟩ := (exact_iff_lifting p).mp hE _ ((mem_orthogonal_iff _ _).mp hz)
  obtain ⟨b,hb⟩ : ∃ b : CH0 p, ModN.mkQ (N*D).val b = u.val (N*D) :=
    Submodule.Quotient.mk_surjective _ _
  have per (v : Place F) :
      ModN.mkQ (N*D).val (localization p v b) = ModN.mkQ (N*D).val (z v) := by
    have h := congrArg (fun y : ∀ v, ModCompletion (Local p v) => (y v).val (N*D)) hu
    change reduceMap (dvd_refl (N*D).val) (localization p v) (u.val (N*D)) = _ at h
    rw [← hb] at h
    exact h
  obtain ⟨w,hw⟩ := (degrees p).inhabited
  have h := congrArg (reduceMap (dvd_refl (N*D).val) ((degrees p).deg w hw)) (per w)
  rw [reduceMap_mkQ,reduceMap_mkQ,(hd w).1 hw,(localization_lifts p b w).1 hw] at h
  obtain ⟨a,hab,ha⟩ := adjust_degree (CH0.degree p) D N c hc b 1 h.symm
  refine ⟨a,ha,fun v => ?_⟩
  have h₁ := congrArg (reduceMap (dvd_refl N.val) (localization p v)) hab
  have h₂ := congrArg (reduceMap (dvd_mul_right N.val D.val) (AddMonoidHom.id _)) (per v)
  exact h₁.trans h₂

/-- Lemma 3.5. The conclusion is in ordinary CH₀ modulo N at *all*
places. The input is orthogonality to the P-primary part only. -/
theorem lemma_3_5 [Finite (ModuloConstants p)] (hp : Variety p)
    (hE : ConjectureEExact p) (c : CH0 p) (hc : 0 < CH0.degree p c)
    (N : ℕ+) (P : Finset ℕ)
    (primes : ∀ l : ℕ, Nat.Prime l → l ∣ N.val * (CH0.degree p c).toNat → l ∈ P)
    (t : Points p) (ht : PrimaryOrthogonal p P t) :
    ∃ a : CH0 p, CH0.degree p a = 1 ∧ ∀ v,
      ModN.mkQ N.val (CH0.scalarExtension v.FieldAt p a) =
        ModN.mkQ N.val (RationalPoint.cls (Adelic.over p v) (t v)) := by
  haveI := hp.nonempty p
  let D : ℕ+ := ⟨(CH0.degree p c).toNat,by omega⟩
  have hD : CH0.degree p c = D.val := (Int.toNat_of_nonneg hc.le).symm
  obtain ⟨z,hz,hd,hmod⟩ := correct_primary p c D hD N P primes t ht
  obtain ⟨a,ha,hs⟩ := approximate_one p hE c D hD N z hz hd
  refine ⟨a,ha,fun v => ordinary_congruence p hp v N.pos _ _ ?_ ?_⟩
  · rw [CH0.scalarExtension_degree,ha,RationalPoint.degree]
  · rw [← localization_eq_quotient]
    exact (hs v).trans (hmod v)

end
end ConjectureE.Transfer
