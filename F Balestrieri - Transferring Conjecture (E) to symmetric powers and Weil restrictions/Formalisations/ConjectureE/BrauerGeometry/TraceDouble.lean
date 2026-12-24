import ConjectureE.BrauerGeometry.TraceSimultaneous

/-! # Descent of a split point along a pair of successive inertias -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

namespace TwoStep

open IsLocalRing
variable (D : TwoStep k)

local notation "sσ" => spec D.outer.σ.toAlgHom.toRingHom
local notation "sρ" => spec D.ρ.toAlgHom.toRingHom
local notation "sτ" => spec D.outer.τ.toAlgHom.toRingHom
local notation "sυ" => spec D.υ.toAlgHom.toRingHom
local notation "sδ" => spec D.inner.τ.toAlgHom.toRingHom
local notation "red" => spec D.reduce.toRingHom
local notation "η" => spec (algebraMap D.outer.R D.outer.E)

variable [CharZero k]

/-- First prolong any lift via properness, then choose a fixed residue-field
lift using the inner trait and lift it equivariantly on the outer trait. -/
theorem lift_pair {p : Y ⟶ space k} (hp : Variety p)
    {b : Brauer.Br Y} (M : SplittingModel p b)
    (u : space D.outer.E ⟶ Y) (hu : u ≫ p = spec (algebraMap k D.outer.E))
    (hf : sτ ≫ u = u) (hf' : sυ ≫ u = u) (hb : brauerPullback u b = 0) :
    ∃ v : space D.outer.E ⟶ M.total, v ≫ M.map = u ∧ sτ ≫ v = v ∧ sυ ≫ v = v := by
  haveI := hp.proper p
  haveI := M.projective.proper _
  obtain ⟨v,hv⟩ := M.lift u hb
  let q := M.map ≫ p
  let sq : ValuativeCommSq q := ⟨D.outer.R,D.outer.E,v,spec (algebraMap k D.outer.R),⟨by
    change v ≫ M.map ≫ p = η ≫ spec (algebraMap k D.outer.R)
    rw [← Category.assoc,hv,hu,spec_comp,← IsScalarTower.algebraMap_eq k D.outer.R D.outer.E]⟩⟩
  have hc : (@UniversallyClosed : MorphismProperty Scheme) q := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  letI : sq.commSq.HasLift := hc.1 sq
  let z := sq.commSq.lift
  have hz : η ≫ z = v := sq.commSq.fac_left
  let y := z ≫ M.map
  have ey : y ≫ p = spec (algebraMap k D.outer.R) :=
    (Category.assoc ..).trans sq.commSq.fac_right
  have hy : η ≫ y = u := by rw [show y = _ from rfl,← Category.assoc,hz,hv]
  have h₁ := extend_fixed D.outer.extends_to p y ey (by rw [hy,hf])
  have h₂ := extend_fixed D.extends_to p y ey (by rw [hy,hf'])
  have h₃ : red ≫ y ≫ p = spec (algebraMap k D.inner.E) := by
    rw [ey,spec_comp]
    exact congrArg spec (RingHom.ext D.reduce.commutes)
  have h₄ : sδ ≫ red ≫ y = red ≫ y := by
    have H : red ≫ sρ = sδ ≫ red := by
      rw [spec_comp,spec_comp];exact congrArg spec (RingHom.ext D.change)
    rw [← Category.assoc,← H,Category.assoc,h₂]
  have h₅ : brauerPullback (red ≫ y) b = 0 := by
    rw [show y = _ from rfl,brauerPullback_comp,AddMonoidHom.comp_apply,
      brauerPullback_comp,AddMonoidHom.comp_apply,M.killed,map_zero,map_zero]
  obtain ⟨a,ha,ea⟩ := invariant_lift D.inner.extends_to D.inner.fixed D.inner.square hp M
    (red ≫ y) ((Category.assoc ..).trans h₃) h₄ h₅
  obtain ⟨x,hx,h₆,h₇⟩ := D.fixed_over M.map y h₁ h₂ a ha ea
  refine ⟨η ≫ x,by rw [Category.assoc,hx,hy],?_,?_⟩
  · have H : η ≫ sσ = sτ ≫ η := by
      rw [spec_comp,spec_comp];exact congrArg spec (RingHom.ext D.outer.extends_to)
    rw [← Category.assoc,← H,Category.assoc,h₆]
  · have H : η ≫ sρ = sυ ≫ η := by
      rw [spec_comp,spec_comp];exact congrArg spec (RingHom.ext D.extends_to)
    rw [← Category.assoc,← H,Category.assoc,h₇]

end TwoStep

end
end ConjectureE.BrauerGeometry.Trace
