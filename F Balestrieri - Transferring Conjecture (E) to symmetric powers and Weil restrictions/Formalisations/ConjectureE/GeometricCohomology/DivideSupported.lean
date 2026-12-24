import ConjectureE.GeometricCohomology.LowDirectImages
import ConjectureE.GeometricCohomology.LiftCochain

/-! # Division by the modulus with prescribed support -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.SupportVariation

open CategoryTheory AlgebraicTopology
open Cohomology Excision Subdivision
variable {X Y Z : TopCat.{0}} {i : Y ⟶ X} {n ℓ : ℕ}
    {K : Type} [CommRing K]

theorem reduce_cut (i : Y ⟶ X) (x : SC X ℤ n) :
    reduceCochain ℓ (cut i ℤ n x) = cut i (ZMod ℓ) n (reduceCochain ℓ x) := rfl

theorem lift_supported (hℓ : ℓ ≠ 0) (hi : Function.Injective i)
    {x : SC X (ZMod ℓ) n} (hx : cut i (ZMod ℓ) n x = 0) :
    ∃ a : SC X ℤ n, cut i ℤ n a = 0 ∧ reduceCochain ℓ a = x := by
  letI := singular_projective X n
  obtain ⟨b,rfl⟩ := lift_cochain x
  rw [← reduce_cut] at hx
  obtain ⟨c,hc⟩ := divide_cochain hℓ hx
  obtain ⟨a,ha⟩ := extend_singular hi ℤ n c
  change cut i ℤ n a = c at ha
  refine ⟨b - (ℓ : ℤ) • a,?_,?_⟩
  · rw [map_sub,map_smul,ha,hc,sub_self]
  · rw [map_sub,map_smulₛₗ,map_natCast,ZMod.natCast_self,zero_smul,sub_zero]

end Node.SupportVariation

end
end ConjectureE.GeometricCohomology
