import ConjectureE.Gabber.TwistedFactors
import ConjectureE.Gabber.SumProjection

/-! # Summing twisted morphisms and controlling the kernel -/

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

open TopologicalSpace
variable {d m l : ℕ}

namespace Twisted
variable {F H : Twisted z ⊤ r}

def Hom.BijectiveOn (f : F.Hom H) (U : X.Opens) : Prop :=
  ∀ a : Point z ⊤, a.P.Inside U → Function.Bijective (f.app a)

def weightOne (F : Twisted z W (l+1)) (e : n ∣ l) : Twisted z W 1 where
  obj := F.obj
  map := F.map
  cart := F.cart
  id := F.id
  comp := F.comp
  weight {_ b} f u x := by
    have hu : (b.P.scalar u).val ^ l = 1 := by
      obtain ⟨j,rfl⟩ := e
      rw [pow_mul,← Units.val_pow_eq_pow_val,Probe.scalar_pow,Units.val_one,one_pow]
    rw [F.weight,pow_succ,hu,one_mul,pow_one]

def weightIso (F : Twisted z W (l+1)) (e : n ∣ l) : F.Iso (F.weightOne e) where
  app _ := LinearEquiv.refl _ _
  natural _ _ := rfl

variable {E : Fin (l+1) → Twisted z ⊤ r} (f : ∀ i, (E i).Hom H)

def total : (product E).Hom H where
  app a := addMaps (fun i => (E i).obj a) (fun i => (f i).app a)
  natural {a b} g x := by
    erw [addMaps_apply,addMaps_apply]
    letI := Module.compHom (H.obj b).obj g.hom
    change (H.cart g).lin.linear (∑ i, (f i).app a (x i)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (f i).natural g (x i)

theorem kernel_bundle (i : Fin (l+1)) (hi : (f i).BijectiveOn W)
    (h : ∀ j, i ≠ j → ((E j).restrict (le_top : W ≤ ⊤)).Bundle m) :
    ((total f).kernel.restrict (le_top : W ≤ ⊤)).Bundle (l*m) := by
  have he (a : Point z W) := sum_projective (m := m)
    (fun j => (E j).obj (a.grow le_top)) (fun j => (f j).app (a.grow le_top)) i
    (hi _ a.inside) (fun j hj => (h j hj).finite a) (fun j hj => (h j hj).proj a)
      (fun j hj => (h j hj).rank a)
  exact ⟨fun a => (he a).1,fun a => (he a).2.1,fun a => (he a).2.2⟩

theorem Coherent.total_kernel {k : Type} [Field k] (p : X ⟶ space k) [LocallyOfFiniteType p]
    (h : ∀ i, (E i).Coherent) : (total f).kernel.Coherent := by
  intro a
  haveI := a.P.noetherian p
  haveI : ∀ i, Module.Finite a.R ((E i).obj a) := fun i => h i a
  haveI : Module.Finite a.R ((product E).obj a) :=
    inferInstanceAs (Module.Finite a.R (∀ i, (E i).obj a))
  exact Module.Finite.of_injective ((total f).ι.app a) Subtype.val_injective

end Twisted

end Twist

end
end ConjectureE.Gabber
