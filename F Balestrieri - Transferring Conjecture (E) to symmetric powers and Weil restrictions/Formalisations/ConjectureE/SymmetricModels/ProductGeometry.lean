import ConjectureE.SymmetricModels.Ordered
import ConjectureE.Weil.WeilGeometry

/-! # Smoothness, properness and integrality of Cartesian powers -/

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

open AuxiliaryProduct
variable {m : ℕ} {p : X ⟶ space k} {s : T ⟶ space k} {π : Fin m → (T ⟶ X)}
    (H : BrauerGeometry.Ordered.Product p s π)

def orderedFan : Fan (fun _ : Fin m => Over.mk p) :=
  Fan.mk (Over.mk s) (fun j => Over.homMk (π j) (H.over j))

def orderedLimit : IsLimit (orderedFan H) := by
  let B := fun _ : Fin m => Over.mk p
  let l (c : Fan B) : c.pt ⟶ Over.mk s :=
    Over.homMk (H.lift c.pt.hom (fun j => (c.proj j).left)
      (fun j => Over.w (c.proj j))) (H.lift_over ..)
  have hl (c : Fan B) (j : Fin m) : (l c).left ≫ π j = (c.proj j).left :=
    H.lift_proj c.pt.hom (fun j => (c.proj j).left) (fun j => Over.w (c.proj j)) j
  refine Fan.IsLimit.mk _ l (fun c j => ?_) (fun c f hf => ?_)
  · exact Over.OverMorphism.ext (hl c j)
  apply Over.OverMorphism.ext
  apply H.ext
  · exact (Over.w f).trans (Over.w (l c)).symm
  intro j
  have he : f.left ≫ π j = (c.proj j).left := congrArg (fun h => h.left) (hf j)
  exact he.trans (hl c j).symm

include H in
theorem ordered_geometry [Smooth p] [GeometricallyIntegral p] :
    Smooth s ∧ GeometricallyIntegral s :=
  Weil.product_geometry _ _ (orderedLimit H) (fun _ => ‹Smooth p›)
    (fun _ => ‹GeometricallyIntegral p›)

include H in
theorem ordered_proper [IsProper p] : IsProper s := by
  let B := fun _ : Fin m => Over.mk p
  let e := (orderedLimit H).conePointUniqueUpToIso (Weil.productConeLimit B)
  haveI : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  haveI : IsProper (product B).hom := property_product _ B (fun _ => ‹IsProper p›)
  change IsProper (orderedFan H).pt.hom
  rw [← Over.w e.hom]
  change IsProper (e.hom.left ≫ (product B).hom)
  infer_instance

end
end ConjectureE.Symmetric
