import ConjectureE.Gabber.LocalDetection

/-! # Detecting vanishing on one marked étale cover -/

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

namespace Twisted
variable {F H J : Twisted z W r} {m : ℕ}

open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem Hom.zero_along (f : F.Hom H) (i : Arrow a b) (h : ∀ x, f.app a x = 0)
    (x : F.obj b) : f.app b x = 0 := by
  refine (F.cart i).induction x (fun y => f.app b y = 0) (map_zero _) ?_ ?_ ?_
  · intro y
    rw [← f.natural,h,(H.cart i).lin.zero]
  · intro s y hy
    rw [map_smul,hy,smul_zero]
  · intro y z hy hz
    rw [map_add,hy,hz,zero_add]

theorem Hom.zero_on_test (f : F.Hom H) (i : a.P.Map b.P)
    (h : ∀ x, f.app a x = 0) (x : F.obj b) : f.app b x = 0 := by
  obtain ⟨S,_,_,_,_,g,_⟩ := Arrow.local_arrow a b i
  apply H.inc_injective b S
  rw [f.natural,(H.cart _).lin.zero]
  exact f.zero_along g h _

theorem Hom.zero_of_cover (f : F.Hom H) {P : Probe X} (i : P.Map b.P)
    (S : Type) [CommRing S] [Algebra P.R S] [Algebra.Etale P.R S]
    [Module.FaithfullyFlat P.R S] (s : Mark z P S) (h : P.Inside W)
    (hf : ∀ x, f.app (s.pt h) x = 0) (x : F.obj b) : f.app b x = 0 := by
  letI : Algebra P.R b.R := i.hom.toAlgebra
  let A := b.R ⊗[P.R] S
  haveI : Algebra.Etale b.R A := inferInstanceAs (Algebra.Etale b.R (b.R ⊗[P.R] S))
  haveI : Module.FaithfullyFlat b.R A := inferInstanceAs
    (Module.FaithfullyFlat b.R (b.R ⊗[P.R] S))
  have he : spec (algebraMap S A) ≫ s.probe.map = (b.refine A).P.map := by
    change spec (algebraMap S A) ≫ s.map = spec (algebraMap b.R A) ≫ b.P.map
    rw [← s.eqMap,← i.comm,← Category.assoc,← Category.assoc,spec_comp,spec_comp]
    exact congrArg (fun u => spec u ≫ P.map)
      ((IsScalarTower.algebraMap_eq P.R S A).symm.trans (IsScalarTower.algebraMap_eq P.R b.R A))
  let j : (s.pt h).P.Map (b.refine A).P := ⟨algebraMap S A,he⟩
  apply H.inc_injective b A
  rw [f.natural,(H.cart _).lin.zero]
  exact f.zero_on_test j hf _

theorem tests [CompactSpace X] (z : Representative X n) :
    ∃ (ι : Type) (_ : Fintype ι) (D : ι → Point z ⊤), ∀ {r : ℕ} {F H : Twisted z ⊤ r}
      (f : F.Hom H), (∀ i x, f.app (D i) x = 0) → ∀ a x, f.app a x = 0 := by
  obtain ⟨ι,hi,U,hU,hu⟩ := affine_cover (X := X)
  let L (i) := Window.ofAffine (hU i)
  choose S hS hA hE hF h using fun i => Mark.cover z (L i).P
  let t (i) := (h i).some
  let P (i) : Point z ⊤ := (t i).pt (fun _ => trivial)
  refine ⟨ι,hi,P,?_⟩
  intro r F H f hf a x
  apply f.zero_of_local a _ x
  intro y
  obtain ⟨i,hy⟩ := hu (a.P.map y)
  exact ⟨U i,hy,fun b hb => f.zero_of_cover ((L i).toProbe b.P hb) (S i) (t i)
    (fun _ => trivial) (hf i)⟩

end Twisted

end Twist

end
end ConjectureE.Gabber
