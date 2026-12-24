import ConjectureE.Adelic.BrauerManin

/-! # Brauer exponents and orthogonality of local families

An exponent of the quotient by constant classes kills the evaluation
of degree-zero local classes before taking invariants. This allows
padding modulo the product of a prime and the exponent while keeping
the divided error orthogonal.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Adelic
open ZeroCycle Brauer Lifting
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) [IsProper p]

def KillsQuotient (e : ℕ) : Prop := ∀ b : Br X, e • b ∈ Br₀ p

omit [NumberField k] [IsProper p] in
theorem exists_exponent [Finite (ModuloConstants p)] : ∃ e : ℕ, 0 < e ∧ KillsQuotient p e := by
  haveI : Finite (Br X ⧸ Br₀ p) := inferInstanceAs (Finite (ModuloConstants p))
  obtain ⟨e,_,H⟩ := even_bound Brauer.torsion (Br₀ p)
  refine ⟨e.val,e.pos,fun b => ?_⟩
  obtain ⟨r,hr,he⟩ := H b
  simpa only [smul_sub, he, sub_zero] using (Br₀ p).nsmul_mem hr e.val

variable (h : ∀ v : Place k, LineAgreement v.FieldAt) (i : LocalInvariants k)
    (hs : FiniteEvaluation p)

abbrev kernelBM := orthogonal (brauerManin p h i hs)

theorem local_kill {e : ℕ} (he : KillsQuotient p e) (v : Place k) (x : Local p v)
    (hx : (degrees p).Lifts v x 0) : localEval p v (h v) (e • x) = 0 := by
  apply AddMonoidHom.ext
  intro b
  obtain ⟨a,ha⟩ := he b
  rw [map_nsmul, AddMonoidHom.nsmul_apply, ← map_nsmul, ← ha,
    localEval_constant _ _ _ _ 0 hx, zero_smul, AddMonoidHom.zero_apply]

theorem kernel_of_local_zero (z : ∀ v, Local p v)
    (hz : ∀ v, localEval p v (h v) (z v) = 0) : z ∈ kernelBM p h i hs := by
  apply (mem_orthogonal_iff _ _).mpr
  apply AddMonoidHom.ext
  intro b
  change ∑ᶠ v, i v (localEval p v (h v) (z v) b) = 0
  simp only [hz, AddMonoidHom.zero_apply, map_zero, finsum_zero]

variable (seq : FieldSequence (degrees p) (fieldInvariant i))

include seq in
theorem kernel_common (z : ∀ v, Local p v) (hz : z ∈ kernelBM p h i hs) :
    ∃ d : ℤ, ∀ v, (degrees p).Lifts v (z v) d := by
  have H := common_of_constants Brauer.torsion (invariant p h i) (finite_invariant p h i hs)
    (brauerPullback p) seq (invariant_constant p h i) (residues z)
    (fun b _ => DFunLike.congr_fun ((mem_orthogonal_iff _ _).mp hz) b)
  obtain ⟨d,hf,hr⟩ := (degrees p).common_of_residues H
  exact ⟨d,fun v => ⟨hf v,hr v⟩⟩

abbrev allLoc := Pi.addMonoidHom (localization p)

include seq in
theorem kernel_diagonal (a : CH0 p) : allLoc p a ∈ kernelBM p h i hs :=
  (mem_orthogonal_iff _ _).mpr (brauerManin_diagonal p h i hs seq (ModCompletion.of a))

theorem lifts_add (v : Place k) {x y : Local p v} {d e : ℤ}
    (hx : (degrees p).Lifts v x d) (hy : (degrees p).Lifts v y e) :
    (degrees p).Lifts v (x + y) (d + e) := by
  constructor
  · intro h; rw [map_add, hx.1 h, hy.1 h]
  · intro h; rw [map_add, hx.2 h, hy.2 h, map_add]

def cycleClasses (Z : ∀ v, ZeroCycle (localScheme p v)) : ∀ v, Local p v :=
  fun v => localClass p v (Z v)

end
end ConjectureE.Adelic
