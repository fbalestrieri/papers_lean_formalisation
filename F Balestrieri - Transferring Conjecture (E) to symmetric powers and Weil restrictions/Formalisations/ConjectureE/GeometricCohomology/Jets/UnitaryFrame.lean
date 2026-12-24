import ConjectureE.GeometricCohomology.DeRham.ComplexBasis

/-! # Unitary frames for positive Hermitian alternating forms -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

namespace Smoothing

open DeRham TopologicalSpace Module
open scoped ComplexConjugate ContDiff

theorem core_basis {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (H : InnerProductSpace.Core ℂ F) {n : ℕ} (h : finrank ℂ F = n) :
    ∃ b : Basis (Fin n) ℂ F, ∀ i j, H.inner (b i) (b j) = if i = j then 1 else 0 := by
  subst n
  letI : InnerProductSpace.Core ℂ F := H
  letI : NormedAddCommGroup F := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ F := InnerProductSpace.ofCore H.toCore
  let b := stdOrthonormalBasis ℂ F
  exact ⟨b.toBasis,fun i j => b.inner_eq_ite i j⟩

namespace Hermitian

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem add (w : Alt E 2) (u v t : E) :
    w ![u+v,t] = w ![u,t] + w ![v,t] :=
  congrArg (fun p : Alt E 1 => p ![t]) (map_add w.curryLeft u v)

theorem smul (w : Alt E 2) (r : ℝ) (u v : E) : w ![r • u,v] = r * w ![u,v] :=
  congrArg (fun p : Alt E 1 => p ![v]) (map_smul w.curryLeft r u)

theorem swap (w : Alt E 2) (u v : E) : w ![u,v] = -w ![v,u] := by
  have he : ![v,u] ∘ Equiv.swap (0:Fin 2) 1 = ![u,v] := by
    funext i
    fin_cases i <;> simp
  exact (congrArg w he.symm).trans (w.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1))

theorem right_smul (w : Alt E 2) (r : ℝ) (u v : E) : w ![u,r • v] = r * w ![u,v] := by
  rw [swap,smul,swap w v u]
  ring

end Hermitian

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
