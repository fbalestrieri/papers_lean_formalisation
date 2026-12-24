import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import ConjectureE.SheafLift.FirstDescent
import ConjectureE.SheafLift.SimplyConnectedFirst

/-! # Brauer finiteness forces vanishing of prime-order geometric Kummer classes -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} {n : ℕ}

theorem primitive_level (k : Type) [Field k] [CharZero k] (hn : 0 < n) :
    ∃ (E : Level k) (ζ : E), IsPrimitiveRoot ζ n := by
  let Ω := AlgebraicClosure k
  haveI : IsGalois k Ω := {}
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω n
  let E := FiniteGaloisIntermediateField.adjoin k ({x} : Set Ω)
  have he : x ∈ E.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin k _ (Set.mem_singleton x)
  exact ⟨E,⟨x,he⟩,IsPrimitiveRoot.of_map_of_injective (f := E.toIntermediateField.val) hx
    E.toIntermediateField.val.injective⟩

theorem split_at_level [NumberField k] (p : X ⟶ space k) [Smooth p] [IsProper p]
    [GeometricallyIntegral p] (fin : FiniteOverExtensions p) (prime : Nat.Prime n)
    (F : Level k) {ζ : F} (h : IsPrimitiveRoot ζ n)
    (z : global (nextObj (rootsOfUnity (scalarExtension F p) n))) :
    ∃ b : global (mid (rootsOfUnity (geometricSpace p) n)), atTest (proj _) _ b = globalNext n (toLevel p F) z := by
  haveI : NumberField F := NumberField.of_module_finite k F
  haveI : IsProper (extensionStructure F p) :=
    inferInstanceAs (IsProper (pullback.snd p (fieldExtensionMap F)))
  haveI : Smooth (extensionStructure F p) :=
    inferInstanceAs (Smooth (pullback.snd p (fieldExtensionMap F)))
  haveI : GeometricallyIntegral (extensionStructure F p) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd p (fieldExtensionMap F)))
  exact Cyclic.split_next (toLevel p F) (extensionStructure F p) (Cyclic.finite_after p fin F)
    prime h (geometricStructure p) (scalarMap_snd p F.toIntermediateField.val) z

theorem prime_first [NumberField k] (p : X ⟶ space k) [Smooth p] [IsProper p]
    [GeometricallyIntegral p] (fin : FiniteOverExtensions p) (prime : Nat.Prime n) :
    FirstZero p n := by
  obtain ⟨E,ζ,hζ⟩ := primitive_level k prime.pos
  apply first_zero_of_lift
  intro z
  obtain ⟨F,u,x,t,ht⟩ := ChartAt.finite_first (p := p) E prime.pos z
  obtain ⟨b,hb⟩ := split_at_level p fin prime F (hζ.map_of_injective (embedding u).injective) x
  exact ⟨b - t,by rw [map_sub,hb,ht,sub_sub_cancel]⟩

end
end ConjectureE.SheafLift
