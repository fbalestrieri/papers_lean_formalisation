import ConjectureE.GeometricCohomology.Restriction.BanachCech
import ConjectureE.GeometricCohomology.Restriction.LineSections
import ConjectureE.GeometricCohomology.Restriction.FiniteCokernel

/-! # Finite first cohomology on compact complex manifolds -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Cartan
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter Metric Complex
variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s t u : Set M} {x : M} {n m : ℕ}

variable {A : Arcs M} {B : Arcs N} {ι κ J : Type}

namespace Line

variable {L : Line A ι} {v : J → ι} {P Q : Blocks L v}

theorem finite_of_compact {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [CompleteSpace D] [CompleteSpace E] [CompleteSpace F]
    (f : E →L[ℂ] F) (g : D →L[ℂ] F)
    (hg : ∀ r > 0, IsCompact (closure (g '' closedBall 0 r)))
    (hs : ∀ y, ∃ x d, f x + g d = y)
    {G H : Type} [AddCommGroup G] [AddCommGroup H] [Module ℂ G] [Module ℂ H]
    (u : G →ₗ[ℂ] H) (hu : Function.Surjective u) (w : G →ₗ[ℂ] F)
    (hw : ∀ x y, f y = w x → u x = 0) : Module.Finite ℂ H := by
  let W := LinearMap.range f.toLinearMap
  haveI : Module.Finite ℂ (F ⧸ W) := finite_cokernel f g hg hs
  let t := W.mkQ.comp w
  have h : LinearMap.ker t ≤ LinearMap.ker u := by
    intro x hx
    obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero W (x := w x)).mp hx
    exact hw x y hy
  haveI : Module.Finite ℂ (G ⧸ LinearMap.ker t) :=
    Module.Finite.of_surjective _ (LinearMap.quotKerEquivRange t).symm.surjective
  apply Module.Finite.of_surjective ((LinearMap.ker t).liftQ u h)
  intro x
  obtain ⟨y,rfl⟩ := hu x
  exact ⟨Submodule.Quotient.mk y,rfl⟩

theorem finite_h1 [CompactSpace M] [T2Space M] (a : Modelled A n) (L : Line A ι) :
    Module.Finite ℂ L.H1 := by
  obtain ⟨J,f,v,P,Q,hp,h⟩ := L.blocks a
  refine finite_of_compact (D := P.cycles) (E := Q.Cozero) (F := Q.cycles)
    (G := L.cycles) (H := L.H1) ?_ ?_ ?_ ?_ L.classOf L.class_onto ?_ ?_
  · exact Q.delta
  · exact Blocks.trim (P := P) (Q := Q) h
  · exact fun r _ => Blocks.trim_compact (P := P) (Q := Q) a h r
  · exact Blocks.lift_cycles (P := P) (Q := Q) hp h
  · exact compactMap Q
  · exact compact_kernel (Q := Q)

end Line

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
