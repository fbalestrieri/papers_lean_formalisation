import ConjectureE.Gabber.TwistedScaleLift
import ConjectureE.Gabber.ScaleExponent

/-! # Extending a morphism by clearing the kernel and cokernel separately -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

open scoped TensorProduct
open Twisted
variable {F H J : Twisted z ⊤ r} {m : ℕ}

namespace Scale
variable (D : Scale z W)

variable {k : Type} [Field k] (p : X ⟶ space k) [LocallyOfFiniteType p] [CompactSpace X]

theorem into_image (hd : D.Cuts) (u : H.Hom J) (hu : u.BijectiveOn W)
    (f : F.Hom J) (hf : F.Coherent) :
    ∃ d : ℕ, ∀ j ≥ d, ∀ a x, (f.comp (contract (D.power j).sectionMap F)).app a x ∈
      LinearMap.range (u.app a) := by
  have he (a : Point z ⊤) (ha : a.P.Inside W) (x : F.obj a) :
      (u.π.comp f).app a x = 0 :=
    (u.π_zero_iff a _).mpr ((hu a ha).2 _)
  obtain ⟨d,hE⟩ := D.kills_large hd (u.π.comp f) hf he
  refine ⟨d,fun j hj a x => (u.π_zero_iff a _).mp ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | tmul x y =>
    change u.π.app a (f.app a ((D.power j).value a y • x)) = 0
    rw [map_smul,map_smul]
    exact hE j hj a y x

include p in
theorem kill_kernel (hd : D.Cuts) (u : H.Hom J) (hu : u.BijectiveOn W)
    (hh : H.Coherent) :
    ∃ d : ℕ, ∀ j ≥ d, ∀ a (y : (D.power j).line.obj a) (t : H.obj a),
      u.app a t = 0 → (D.power j).value a y • t = 0 := by
  have hk : u.kernel.Coherent := by
    intro a
    haveI := a.P.noetherian p
    haveI := hh a
    exact Module.Finite.of_injective (u.ι.app a) Subtype.val_injective
  have he (a : Point z ⊤) (ha : a.P.Inside W) (x : u.kernel.obj a) : u.ι.app a x = 0 :=
    (hu a ha).1 ((LinearMap.mem_ker.mp x.property).trans (map_zero _).symm)
  obtain ⟨d,hE⟩ := D.kills_large hd u.ι hk he
  exact ⟨d,fun j hj a y t ht => hE j hj a y ⟨t,ht⟩⟩

include p in
theorem clear_large (hd : D.Cuts) (u : H.Hom J) (hu : u.BijectiveOn W)
    (f : F.Hom J) (hf : F.Coherent) (hh : H.Coherent) :
    ∃ d : ℕ, ∀ j ≥ d, ∃ g :
      ((F.tensor (D.power j).line).tensor (D.power j).line).Hom H,
      ∀ a : Point z ⊤, a.P.Inside W → Function.Bijective (f.app a) →
        Function.Bijective (g.app a) := by
  obtain ⟨k,hA⟩ := D.into_image hd u hu f hf
  obtain ⟨l,hB⟩ := D.kill_kernel p hd u hu hh
  refine ⟨max k l,fun j hj => ?_⟩
  let A := D.power j
  let v := f.comp (contract A.sectionMap F)
  obtain ⟨g,hg⟩ := A.lift u v (hA j (le_of_max_le_left hj)) (hB j (le_of_max_le_right hj))
  refine ⟨g,fun a ha he => ?_⟩
  have hv : Function.Bijective (v.app a) := he.comp (contract_bijective _ _ _ (A.invertible a ha))
  have hi : Function.Bijective (u.app a ∘ g.app a) := by
    rw [show (u.app a ∘ g.app a) =
      v.app a ∘ (contract A.sectionMap (F.tensor A.line)).app a from funext (hg a)]
    exact hv.comp (contract_bijective _ _ _ (A.invertible a ha))
  refine ⟨fun _ _ h => hi.1 (congrArg (u.app a) h),fun y => ?_⟩
  obtain ⟨x,hx⟩ := hi.2 (u.app a y)
  exact ⟨x,(hu a ha).1 hx⟩

include p in
theorem clear (hd : D.Cuts) (u : H.Hom J) (hu : u.BijectiveOn W)
    (f : F.Hom J) (hf : F.Coherent) (hh : H.Coherent) :
    ∃ (E : Twisted z ⊤ r) (g : E.Hom H), E.Coherent ∧
      (∀ {V : X.Opens} {m : ℕ}, (F.restrict (le_top : V ≤ ⊤)).Bundle m →
        (E.restrict (le_top : V ≤ ⊤)).Bundle m) ∧
      ∀ a : Point z ⊤, a.P.Inside W → Function.Bijective (f.app a) →
        Function.Bijective (g.app a) := by
  obtain ⟨d,hd'⟩ := D.clear_large p hd u hu f hf hh
  obtain ⟨g,hg⟩ := hd' d le_rfl
  let A := D.power d
  exact ⟨_,g,(hf.tensor A.bundle.coherent).tensor A.bundle.coherent,
    fun h => A.bundle_tensor (A.bundle_tensor h),hg⟩

end Scale

end Twist

end
end ConjectureE.Gabber
