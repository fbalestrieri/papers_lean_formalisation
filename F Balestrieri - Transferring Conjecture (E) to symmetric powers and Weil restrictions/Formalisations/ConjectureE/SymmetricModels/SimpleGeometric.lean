import ConjectureE.SymmetricModels.OrderSimplyConnected
import ConjectureE.SymmetricModels.ProductGeometry

/-! # Simple connectedness of a smooth compactification of a symmetric configuration -/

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

open Arcs
open scoped PowerSeries
namespace Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : X ⟶ space k} {s : V ⟶ space k}
  (D : Ordered p s ι)

open EtaleScheme NumberField ConjectureEGeometry.EtaleBrauer

theorem trivial_ground {m : ℕ} [Nontrivial (Fin m)] (E : Ordered p s (Fin m))
    [IsAlgClosed k] [CharZero k] [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (o : V ⟶ Y) [IsOpenImmersion o] [Nonempty V]
    (r : Y ⟶ space k) [Smooth r] [IsProper r] [GeometricallyIntegral r] (ho : o ≫ r = s)
    (e : k →+* ℂ) (h : FirstVanishes X) : TrivialCovers Y := by
  obtain ⟨smooth,integral⟩ := ordered_geometry E.product
  haveI := ordered_proper E.product
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton p
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton r
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton E.b
  haveI : Nonempty E.U := ⟨(E.q.surjective (Classical.arbitrary V)).choose⟩
  haveI := isIntegral_of_isOpenImmersion E.j
  haveI : IsSeparated s := by rw [← ho]; infer_instance
  exact E.trivial_model (o := o) r ho e h

end Ordered
end
end ConjectureE.Symmetric
