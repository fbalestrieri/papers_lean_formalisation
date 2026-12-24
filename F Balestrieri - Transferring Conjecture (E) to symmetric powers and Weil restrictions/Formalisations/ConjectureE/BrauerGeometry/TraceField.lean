import ConjectureE.BrauerGeometry.TracePairExact
import ConjectureE.SheafLift.FieldRestriction

/-! # Inertia comparison of two-cocycles over fields -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

variable [Algebra F E] [Algebra.Etale F E] {τ ρ : E →ₐ[F] E}
    {x : integers (space F) ⟶ two (gm F)} {a b d : Eˣ}

theorem field_obstructions
    (h : PairDefect (gm F) (arrow τ) (arrow ρ) (value x (test F E))
      (unit F E a) (unit F E b) (unit F E d))
    (ht : ∀ u, τ (τ u) = u) (hr : ∀ u, ρ (ρ u) = u)
    (hc : ∀ u, τ (ρ u) = ρ (τ u)) (hz : classOf.{0} x = 0) :
    ∃ r s : Eˣ, a.val = r.val * τ r.val ∧ d.val = s.val * ρ s.val ∧
        b.val * (s.val * ρ r.val) = r.val * τ s.val := by
  have hd : arrow τ ≫ arrow τ = 𝟙 _ := by
    rw [arrow_comp, show τ.comp τ = AlgHom.id F E from AlgHom.ext ht]
    exact MorphismProperty.Over.Hom.ext (Spec.map_id _)
  have he : arrow τ ≫ arrow ρ = arrow ρ ≫ arrow τ := by
    rw [arrow_comp,arrow_comp,show τ.comp ρ = ρ.comp τ from AlgHom.ext hc]
  have hi : arrow ρ ≫ arrow ρ = 𝟙 _ := by
    rw [arrow_comp, show ρ.comp ρ = AlgHom.id F E from AlgHom.ext hr]
    exact MorphismProperty.Over.Hom.ext (Spec.map_id _)
  rw [← res_value x (overTop F E)] at h
  rw [← cohom_value,cohom_vanish] at hz
  obtain ⟨p,q,hp,hd,hq⟩ := h.exact_of_lift (overTop F E) (pid_lift F E) hd hi he hz
  obtain ⟨r,rfl⟩ := (unit_bijective F E).surjective p
  obtain ⟨s,rfl⟩ := (unit_bijective F E).surjective q
  rw [res_unit,← unit_mul] at hp hd
  rw [res_unit,res_unit,eq_sub_iff_add_eq,← unit_mul,← unit_mul,← unit_mul] at hq
  exact ⟨r,s,congrArg Units.val ((unit_bijective F E).injective hp),
    congrArg Units.val ((unit_bijective F E).injective hd),
    congrArg Units.val ((unit_bijective F E).injective hq)⟩

end
end ConjectureE.BrauerGeometry.Trace
