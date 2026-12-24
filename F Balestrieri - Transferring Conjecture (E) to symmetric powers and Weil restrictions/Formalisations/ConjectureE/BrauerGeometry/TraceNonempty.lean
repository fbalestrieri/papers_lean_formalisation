import ConjectureE.BrauerGeometry.TraceGeneration
import ConjectureE.SymmetricModels.Configuration

/-! # Nonempty configuration spaces on positive-dimensional varieties -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.GeometricModels

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]
open Symmetric EtaleBrauer NumberField ProjectiveQuotient AuxiliaryIncidence
attribute [local instance] MvPolynomial.gradedAlgebra
variable [NumberField k] {p : X ⟶ space k} [IsProper p] {σ : Type}
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    {m d : ℕ} {l : Fin m}

omit [IsProper p] in
theorem ordered_nonempty [Nontrivial X] (hp : Variety p) (hm : 2 ≤ m) :
    Nonempty (globalConfiguration p (i := i) (Fin m)).toScheme := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have hn : a ≠ b := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  haveI := hp.integral p
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  obtain ⟨D,x,hx,he,-,-⟩ := Arcs.two_actions p a b hn 1 (.inl rfl)
  let A := Atlas.ordered_product p (i := i) (ι := Fin m)
  let u := A.lift (spec (algebraMap k D.outer.E)) x he
  let z := IsLocalRing.closedPoint D.outer.E
  refine ⟨⟨_,(Atlas.ordered_hit p u z).mpr ?_⟩⟩
  change Function.Injective (fun j => A.lift _ x he ≫ _)
  simpa only [A,BrauerGeometry.Ordered.Product.lift_proj] using hx

end
end ConjectureE.GeometricModels
