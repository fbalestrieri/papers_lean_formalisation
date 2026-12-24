import ConjectureE.BrauerGeometry.TraceEquivariant
import ConjectureE.BrauerGeometry.TraceTraits

/-! # Simultaneous fixed points on the two-stage trait -/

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
local notation "sδ" => spec D.inner.τ.toAlgHom.toRingHom
local notation "red" => spec D.reduce.toRingHom

theorem reduce_fixed (a : D.outer.R) : D.reduce (D.outer.σ a) = D.reduce a := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  change D.reduce.toRingHom _ = _
  rw [← RingHom.mem_ker, ker_eq_maximalIdeal D.reduce.toRingHom
    (fun x => ⟨_,D.retract x⟩),
    ← ker_eq_maximalIdeal (residue D.outer.R) residue_surjective,RingHom.mem_ker,map_sub,
    D.outer.fixed,sub_self]

theorem fixed_over (p : X ⟶ Y) [Smooth p] (y : space D.outer.R ⟶ Y)
    (hy : sσ ≫ y = y) (hy' : sρ ≫ y = y)
    (x : space D.inner.E ⟶ X) (hx : x ≫ p = red ≫ y) (he : sδ ≫ x = x) :
    ∃ z : space D.outer.R ⟶ X, z ≫ p = y ∧ sσ ≫ z = z ∧ sρ ≫ z = z := by
  let a : Bool → D.outer.R →+* D.outer.R :=
    fun i => if i then D.ρ.toAlgHom.toRingHom else D.outer.σ.toAlgHom.toRingHom
  let b : Bool → D.inner.E →+* D.inner.E :=
    fun i => if i then D.inner.τ.toAlgHom.toRingHom else RingHom.id _
  have hc : ∀ i t, a i (D.const t) = D.const (b i t) := by
    intro i t
    cases i
    · exact D.fixed_const t
    exact D.change_const t
  have ht : ∀ i t, D.reduce (a i t) = b i (D.reduce t) := by
    intro i t
    cases i
    · exact D.reduce_fixed t
    exact D.change t
  obtain ⟨z,hz,h⟩ := smooth_lift (d := D.reduce.toRingHom) (c := D.const.toRingHom)
    D.retract hc ht p y (by intro i;cases i;exact hy;exact hy') x hx (by
      intro i;cases i
      · change spec (RingHom.id _) ≫ _ = _
        rw [show spec (RingHom.id D.inner.E) = 𝟙 _ from Spec.map_id _,Category.id_comp]
      exact he)
  exact ⟨z,hz,h false,h true⟩

end TwoStep

end
end ConjectureE.BrauerGeometry.Trace
