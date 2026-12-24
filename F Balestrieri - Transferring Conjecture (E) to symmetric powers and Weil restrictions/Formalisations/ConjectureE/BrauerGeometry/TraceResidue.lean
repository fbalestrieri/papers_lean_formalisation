import ConjectureE.BrauerGeometry.TraceSimultaneous
import ConjectureE.BrauerGeometry.TraceIntegerNorm
import Mathlib.RingTheory.WittVector.IsPoly

/-! # The two residue tests on constant factors -/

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

theorem residue_test (a b : kˣ) (r s : D.outer.Rˣ)
    (hr : algebraMap k D.outer.R a.val = r.val * D.outer.σ r.val)
    (h : algebraMap k D.outer.R b.val * (s.val * D.ρ r.val) = r.val * D.outer.σ s.val) :
    (∃ t : kˣ, t * t = a) ∧ b = 1 := by
  have he := congrArg D.reduce hr
  rw [map_mul,D.reduce_fixed,D.reduce.commutes,← pow_two] at he
  obtain ⟨t,ht⟩ := D.scalars a.val _ he.symm
  have ht' : t * t = a := by
    apply (algebraMap k D.inner.E).injective
    rw [map_mul,ht,← pow_two,← he]
  have hn : IsUnit t := isUnit_of_mul_isUnit_left (show IsUnit (t * t) by rw [ht'];exact a.isUnit)
  refine ⟨⟨hn.unit, Units.ext ht'⟩,?_⟩
  have hv := congrArg D.reduce h
  rw [map_mul,map_mul,map_mul,D.reduce_fixed,D.change,← ht,D.inner.τ.commutes,
    D.reduce.commutes,mul_comm (algebraMap k D.inner.E t)] at hv
  apply Units.ext
  apply (algebraMap k D.inner.E).injective
  change _ = algebraMap k D.inner.E 1
  rw [map_one]
  apply mul_right_cancel₀ (mul_ne_zero (s.isUnit.map D.reduce).ne_zero
    (hn.map (algebraMap k D.inner.E)).ne_zero)
  rw [one_mul,hv]

theorem norm_test (a b d : kˣ) (r s : D.outer.Eˣ)
    (hr : algebraMap k D.outer.E a.val = r.val * D.outer.τ r.val)
    (hs : algebraMap k D.outer.E d.val = s.val * D.υ s.val)
    (h : algebraMap k D.outer.E b.val * (s.val * D.υ r.val) = r.val * D.outer.τ s.val) :
    (∃ t : kˣ, t * t = a) ∧ b = 1 := by
  let i := algebraMap k D.outer.R
  have hi : ∀ u : k, algebraMap D.outer.R D.outer.E (i u) = algebraMap k D.outer.E u :=
    fun u => (IsScalarTower.algebraMap_apply k D.outer.R D.outer.E u).symm
  obtain ⟨x,hx⟩ := integer_norm
    (σ := D.outer.σ.toAlgHom.toRingHom) (τ := D.outer.τ.toAlgHom.toRingHom)
    D.outer.extends_to r (Units.map i.toMonoidHom a) (hr.symm.trans (hi _).symm)
  obtain ⟨y,hy⟩ := integer_norm
    (σ := D.ρ.toAlgHom.toRingHom) (τ := D.υ.toAlgHom.toRingHom)
    D.extends_to s (Units.map i.toMonoidHom d) (hs.symm.trans (hi _).symm)
  apply D.residue_test a b x y
  · apply IsFractionRing.injective D.outer.R D.outer.E
    rw [map_mul,D.outer.extends_to,hx,hi,hr]
  · apply IsFractionRing.injective D.outer.R D.outer.E
    rw [map_mul,map_mul,map_mul,D.extends_to,D.outer.extends_to,hx,hy,hi,h]

end TwoStep

end
end ConjectureE.BrauerGeometry.Trace
