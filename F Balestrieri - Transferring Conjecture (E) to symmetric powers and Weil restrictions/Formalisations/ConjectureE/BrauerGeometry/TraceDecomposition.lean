import ConjectureE.BrauerGeometry.TraceOpenVariety
import ConjectureE.BrauerGeometry.ProductKummer
import ConjectureE.SymmetricModels.BaseChange

/-! # Kummer decomposition of the geometric ordered open -/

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

open ProjectiveSpace
open TopologicalSpace
variable {V : Scheme.{0}} {p : X ⟶ space k} {s : V ⟶ space k} {m d n : ℕ}

open RootTrace
namespace Configuration
open Symmetric.Ordered.Change
variable [Nonempty (Fin m)] (D : Symmetric.Ordered p s (Fin m))

abbrev geoSquare (p : X ⟶ space k) : IsPullback (geometricProjection p)
    (geometricStructure p) p (fieldExtensionMap (AlgebraicClosure k)) :=
  IsPullback.of_hasPullback ..

def geo : Symmetric.Ordered (geometricStructure p) (geometricStructure s) (Fin m) :=
  model (D := D) (geoSquare p) (geoSquare s) (geoSquare (D.j ≫ D.b)) (geoSquare D.b)

abbrev member (i : Fin m) : geometricSpace (D.j ≫ D.b) ⟶ geometricSpace p :=
  (geo D).j ≫ (geo D).π i

theorem member_projection (i : Fin m) : member D i ≫ geometricProjection p =
    geometricProjection (D.j ≫ D.b) ≫ D.j ≫ D.π i := by
  let A := geoSquare p
  let C := geoSquare s
  let H := geoSquare (D.j ≫ D.b)
  let G := geoSquare D.b
  have he : (geo D).π i ≫ geometricProjection p = geometricProjection D.b ≫ D.π i :=
    Symmetric.Ordered.Change.proj (D := D) A C H G i
  have hj : geometricProjection (D.j ≫ D.b) ≫ D.j = (geo D).j ≫ geometricProjection D.b :=
    (j_sq (D := D) A C H G).w
  rw [member,Category.assoc,he,← Category.assoc,← hj,Category.assoc]

theorem member_structure (i : Fin m) : member D i ≫ geometricStructure p =
    geometricStructure (D.j ≫ D.b) := by
  rw [member,Category.assoc,(geo D).product.over]
  exact (geoSquare D.b).lift_snd
    (geometricProjection (D.j ≫ D.b) ≫ D.j) (geometricStructure (D.j ≫ D.b))
    (by rw [Category.assoc]; exact (geoSquare (D.j ≫ D.b)).w)

theorem first_second [NumberField k] (hp : Variety p)
    [SmoothOfRelativeDimension d p] (hd : 2 ≤ d) (hz : FirstZeros p) :
    FirstZeros (D.j ≫ D.b) ∧ ∀ n : ℕ, 0 < n →
      Function.Bijective (fun a : Fin m → H (geometricSpace p) n 2 =>
        ∑ i, rootsPullback (member D i) n 2 (a i)) := by
  let L := AlgebraicClosure k
  let u := fieldExtensionMap (K := k) L
  let e := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  have h : Variety (geometricStructure p) := variety_extension p hp u
  have h' : Variety (geo D).b :=
    variety_extension D.b (ordered_variety D.product hp ((Nat.zero_le _).trans_lt (Classical.arbitrary (Fin m)).isLt)) u
  haveI := h.integral (geometricStructure p)
  haveI := SmoothDimension.dimension_on_pullback (geoSquare p)
    (inferInstance : SmoothOfRelativeDimension d p)
  have dim := dimension_two (p := geometricStructure p) hd
  exact ⟨fun _ hn => (geo D).product.first e h' h (geo D).distinct dim hn hz,
    fun _ hn => (geo D).product.second e h' h (geo D).distinct dim hn hz⟩

end Configuration

end
end ConjectureE.BrauerGeometry.Trace
