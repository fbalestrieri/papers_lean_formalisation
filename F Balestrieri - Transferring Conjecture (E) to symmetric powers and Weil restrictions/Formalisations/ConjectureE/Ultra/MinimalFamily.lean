import ConjectureE.Ultra.PairFamily

/-! # A family of agreeing pairs with geometrically integral generic fibre -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open CurveMap ConjectureEGeometry.ChowFiniteOrder

variable {k : Type} [Field k] {X S T V : Scheme.{0}} (p : X ⟶ space k) [IsProper p] (n : ℕ)

attribute [local instance] CurveMap.affine_change CurveMap.open_dominant_map
  CurveMap.normalization_dominant

def EnoughDiagonal [IsIntegral X] : Prop :=
  ∀ x : X, ∃ D : DiagonalFamily p n, x ∈ Set.range D.left

variable [IsIntegral (pullback p p)]

namespace PairFamily

def degree (W : PairFamily p n) := normalizationDegree W.f

theorem minimal (h : Nonempty (PairFamily p n)) :
    ∃ W : PairFamily p n, ∀ U : PairFamily p n, degree p n W ≤ degree p n U := by
  classical
  let P (d : ℕ) := ∃ W : PairFamily p n, degree p n W = d
  have hp : ∃ d, P d := ⟨_,h.some,rfl⟩
  obtain ⟨W,hw⟩ := Nat.find_spec hp
  exact ⟨W,fun U => hw ▸ Nat.find_min' hp ⟨U,rfl⟩⟩

variable [Smooth p] [CharZero k]

/-- Every base point can be moved to the generic point. The comparison
of relative normalizations transfers étaleness back to the original point. -/
theorem etale_minimal (H : EnoughDiagonal (pairBase p) n) (W : PairFamily p n)
    (h : ∀ U : PairFamily p n, degree p n W ≤ degree p n U) :
    Etale W.f.fromNormalization := by
  apply etale_above_all
  intro x
  obtain ⟨D,hx⟩ := H x
  obtain ⟨t,ht,he⟩ := reach_generic (pairBase p) D.g x hx
  let U := W.move D
  haveI := D.integral_left W.f
  haveI := D.integral_right U.f
  have e : (𝟙 U.T) ≫ U.f = pullback.snd W.f D.left ≫ D.right := Category.id_comp _
  have tr := (normalization_transport (pairBase p) W.f U.f D.left D.right (𝟙 U.T) e
    (h U)).2 t
  haveI := finite_type_normalization U.f (pairBase p)
  change D.left t = x at ht
  change D.right t = genericPoint ↥(pullback p p : Scheme.{0}) at he
  rw [ht,he] at tr
  exact tr.mpr (generic_etale_above U.f.fromNormalization (pairBase p))

theorem exists_trivial (H : EnoughDiagonal (pairBase p) n)
    (h : Nonempty (PairFamily p n)) [GeometricallyIntegral p]
    (hs : GeometricallySimplyConnected p) :
    ∃ W : PairFamily p n, IsIso W.f.fromNormalization := by
  obtain ⟨W,hw⟩ := minimal p n h
  haveI := etale_minimal p n H W hw
  exact ⟨W,geometric_normalization_iso (pairBase p) (simply_connected_square p hs) W.f⟩

theorem exists_geometric (H : EnoughDiagonal (pairBase p) n)
    (h : Nonempty (PairFamily p n)) [GeometricallyIntegral p]
    (hs : GeometricallySimplyConnected p) :
    ∃ W : PairFamily p n,
      GeometricallyIntegral (pullback.snd W.f (genericMorphism (pullback p p))) := by
  obtain ⟨W,_⟩ := exists_trivial p n H h hs
  exact ⟨W,generic_geometric_of_normalization (pairBase p) W.f⟩

end PairFamily

end
end ConjectureE.Ultra
