import ConjectureE.SymmetricModels.SimpleGeometric
import ConjectureE.SymmetricModels.Configuration
import ConjectureE.BrauerGeometry.TraceArithmeticUnits
import ConjectureE.SymmetricModels.BaseChange

/-! For m ≥ 2 the ordered cover of the configuration space gives
geometric simple connectedness of a smooth proper model of the symmetric
power when the first geometric Kummer groups of X vanish. -/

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

theorem geometric_of_first {m : ℕ} [Nontrivial (Fin m)] (E : Ordered p s (Fin m))
    [NumberField k] [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (o : V ⟶ Y) [IsOpenImmersion o] [Nonempty V]
    (r : Y ⟶ space k) [Smooth r] [IsProper r] [GeometricallyIntegral r] (ho : o ≫ r = s)
    (van : FirstVanishes (geometricSpace p)) : GeometricallySimplyConnected r := by
  let L := AlgebraicClosure k
  let u := spec (algebraMap k L)
  haveI : Surjective u := ⟨fun _ => ⟨IsLocalRing.closedPoint L,Subsingleton.elim ..⟩⟩
  haveI : Nonempty (pullback s u : Scheme.{0}) :=
    ⟨((pullback.fst s u).surjective (Classical.arbitrary V)).choose⟩
  let A := IsPullback.of_hasPullback p u
  let C := IsPullback.of_hasPullback s u
  let H := IsPullback.of_hasPullback (E.j ≫ E.b) u
  let G := IsPullback.of_hasPullback E.b u
  let E' := Change.model (D := E) A C H G
  let o' := pullback.lift (pullback.fst s u ≫ o) (pullback.snd s u)
    (show (pullback.fst s u ≫ o) ≫ r = pullback.snd s u ≫ u
      by rw [Category.assoc,ho,pullback.condition])
  have ho' : o' ≫ pullback.snd r u = pullback.snd s u := pullback.lift_snd ..
  have sq : IsPullback (pullback.fst s u) o' o (pullback.fst r u) := by
    refine IsPullback.of_bot ?_ (show pullback.fst s u ≫ o = o' ≫ pullback.fst r u
      from (pullback.lift_fst ..).symm) (IsPullback.of_hasPullback r u)
    rw [ho,ho']
    exact C
  haveI : IsOpenImmersion o' := MorphismProperty.of_isPullback sq ‹IsOpenImmersion o›
  have h : FirstVanishes (pullback p u) := van
  let e := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  exact E'.trivial_ground o' (pullback.snd r u) ho' e h

end Ordered
end
end ConjectureE.Symmetric

open ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer.Symmetric
open ZeroCycle Adelic GeometricModels Infinitesimal SheafLift BrauerGeometry.Trace
noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    {p : X ⟶ space k} [IsProper p] {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)}
    [IsClosedImmersion i] {m : ℕ} {l : Fin m}

/-- First cohomology vanishes on the resolution in degrees m ≥ 2. -/
theorem first_multi (M : MarkedResolution p i l) (hp : Variety p)
    (van : FirstZeros p) (hm : 2 ≤ m)
    (hw : Nonempty (globalConfiguration p (i := i) (Fin m)).toScheme) :
    FirstZeros M.s := by
  haveI : Nontrivial (Fin m) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,
    fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)⟩⟩
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  haveI := M.variety.smooth
  have sc := (ConjectureE.Symmetric.Atlas.system p M hp hw).geometric_of_first M.o M.s M.ho van
  exact fun _ hn => simply_connected_first M.s sc hn

end
end ConjectureE.Transfer.Symmetric
