import Transfer.SymmetricKummerBoundary
import Transfer.SymmetricTraceOrdered
import ConjectureE.BrauerGeometry.ProductExtended

/-! # Lemma 3.3(i) on marked resolutions -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.SymmetricTrace
open Infinitesimal SheafLift SheafLift.RootTrace
open BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {k L ι : Type} [Field k] [Field L] {X V T U Y Z : Scheme.{0}}
    {p : X ⟶ space k} {s : T ⟶ space k} {π : ι → (T ⟶ X)}
    {n m d : ℕ}

open Adelic Brauer BrauerGeometry.Trace GeometricModels ProjectiveSpace

variable {v : V ⟶ space k} {q : Y ⟶ space k} {E : FlatDiagram q p} {o : V ⟶ Y}
    [NumberField k]

/-- Pulling a constant trace back to the ordered open detects the original
class, even without any assumption on the rational points of X. -/
theorem trace_injective [ConnectedSpace Y] [Nonempty (Fin m)] [Nonempty V]
    (D : Symmetric.Ordered p v (Fin m)) (hp : Variety p) (hz : FirstZeros p)
    (ho : o ≫ q = v) (h : D.Transfer E o) : Function.Injective E.traceModulo := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (Br₀ p) u
  change modConstants q (E.trace b) = 0 at hu
  obtain ⟨c,hc⟩ := (QuotientAddGroup.eq_zero_iff _).mp hu
  exact sum_detects D hp hz b c (ordered_constant D hp h ho b c hc)

/-- The comparison on any compactification equipped with the ordered
Kummer transfer. -/
theorem trace_comparison [ConnectedSpace Y] [Nonempty (Fin m)] [Nonempty V]
    (D : Symmetric.Ordered p v (Fin m))
    (hp : Variety p) [SmoothOfRelativeDimension d p] (hd : 2 ≤ d) (hz : FirstZeros p)
    (hq : Variety q) [IsOpenImmersion o] (ho : o ≫ q = v) (h : D.Transfer E o) :
    Function.Bijective E.traceModulo :=
  ⟨trace_injective D hp hz ho h,E.generates_iff.mp (generates D hp hd hz hq ho h)⟩

attribute [local instance] MvPolynomial.gradedAlgebra
open ProjectiveQuotient ZeroCycle
variable [IsProper p] {σ : Type}
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    {l : Fin m} (M : MarkedResolution p i l) (hp : Variety p)
    (hz : FirstZeros p)
    (hw : Nonempty (globalConfiguration p (i := i) (Fin m)).toScheme)
    [SmoothOfRelativeDimension d p] (hd : 2 ≤ d)

include hp hz hw hd

/-- Lemma 3.3(i) on the marked resolution after finite extension L/k.
For X of dimension at least two with vanishing geometric first Kummer cohomology,
the trace is bijective on Brauer groups modulo constants. -/
theorem trace_bijective_over (L : Type) [Field L] [Algebra k L] [Module.Finite k L]
    [ConnectedSpace (extended L M.s)] :
    Function.Bijective (M.diagram.extend L).traceModulo := by
  haveI : Nonempty (Fin m) := ⟨l⟩
  haveI : NumberField L := NumberField.of_module_finite k L
  obtain ⟨W,t,D,j,_,hj,_,h⟩ := M.transfer_over hp hw L
  have hp' : Variety (structureMap L p) := variety_extension p hp (toBase k L)
  have hq' : Variety (structureMap L M.s) := variety_extension M.s M.variety (toBase k L)
  haveI := SmoothDimension.dimension_on_pullback (IsPullback.of_hasPullback p (toBase k L))
    (inferInstance : SmoothOfRelativeDimension d p)
  let a : L →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have hz' : FirstZeros (structureMap L p) :=
    fun n hn => first_zero_over p a (hz n hn)
  exact trace_comparison D hp' hd hz' hq' hj h

end
end ConjectureE.Transfer.SymmetricTrace
