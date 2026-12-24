import ConjectureE.SymmetricModels.DiscAction

/-! # A transposition realised by the sign involution at every rational point -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open BrauerGeometry.Trace
open scoped PowerSeries
namespace Arcs
variable {F : Type} [Field F] [Algebra k F]

open PowerSeries

theorem one_action (p : X ⟶ space k) [Smooth p]
    [AlgebraicGeometry.IsIntegral X] [Nontrivial X] [CharZero k]
    (x : space k ⟶ X) (hx : x ≫ p = 𝟙 _)
    {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) (hij : i ≠ j) :
    ∃ a : ι → (space k⟦X⟧ ⟶ X),
      Function.Injective (fun l => spec (algebraMap k⟦X⟧ (SeriesField k)) ≫ a l) ∧
      (∀ l, a l ≫ p = spec (algebraMap k k⟦X⟧)) ∧
      (∀ l, spec constantCoeff ≫ a l = x) ∧
      ∀ l, spec (rescale (-1)) ≫ a l = a (Equiv.swap i j l) := by
  haveI := isClosedImmersion_of_comp_eq_id p x hx
  obtain ⟨b⟩ := based p x hx
  let c := RingHom.id k
  let w := indices k ι
  refine ⟨b.path c i j w,b.path_distinct c i j w (indices_injective k ι),?_,?_,?_⟩
  · intro l
    exact b.path_over c i j w l
  · intro l
    rw [b.path_center,show spec c = 𝟙 _ from Spec.map_id _,Category.id_comp]
  intro l
  exact b.path_sign c i j w l hij

end Arcs
end
end ConjectureE.Symmetric
