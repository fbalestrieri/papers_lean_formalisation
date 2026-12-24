import ConjectureE.Gabber.ExtendedProbes
import ConjectureE.Gabber.ExtensionTransfer

/-! # Finite free direct images of twisted bundles and the affine case -/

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

open OpenPair
namespace Principal
variable {z : Representative (space R) n} {W : (space R).Opens}

variable {k : Type} [Field k] [Infinite k] (p : space R ⟶ space k) [LocallyOfFiniteType p]

open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra coordAlgebra

variable (B) [Algebra R B]
    (F : Twisted (pullRep (spec (algebraMap R B)) z) ⊤ r)

def directImage (W : (space R).Opens) : Twisted z W r where
  obj a := Extension.under (A := a.R) (R := R) (B := B) (F.obj (extended B a))
  map f := F.map (extendArrow B f)
  cart {a b} f := Extension.restrict
    (M := F.obj (extended B a)) (N := F.obj (extended B b))
    (coordMap f) (F.cart (extendArrow B f))
  id a x := by rw [extend_id]; exact F.id _ x
  comp f g x := by rw [F.comp,extend_comp]
  weight {a b} f u x := by
    have e : extendArrow B (f.adjust u) =
        (extendArrow B f).adjust (((extension B b).chain n).coeff u) :=
      Change.arrow_adjust (extension B a) (extension B b) f (extensionMap B f)
        (Extension.induced_left B (coordMap f)) u
    rw [e,F.weight]
    change (((extension B b).target.scalar (((extension B b).chain n).coeff u)).val ^ r) • F.map (extendArrow B f) x =
      (extension B b).hom ((b.P.scalar u).val ^ r) • F.map (extendArrow B f) x
    rw [Change.scalar,map_pow]
    rfl

include p in
omit [Infinite k] in
theorem extended_generated [Module.Finite R B] (a : Point z W) :
    ∃ (_ : Algebra k (a.R ⊗[R] B)) (d : ℕ), Generated k (a.R ⊗[R] B) d := by
  let U := (extension B a).target
  let q := spec (algebraMap R B)
  haveI : IsFinite q := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  let f := Spec.preimage (U.map ≫ q ≫ p)
  letI : Algebra k U.R := f.hom.toAlgebra
  haveI : Algebra.FiniteType k U.R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := f)).mp
      (by rw [show Spec.map f = U.map ≫ q ≫ p from Spec.map_preimage _]; infer_instance))
  obtain ⟨s,e⟩ := Algebra.FiniteType.out (R := k) (A := U.R)
  exact ⟨f.hom.toAlgebra,s.card,s,le_rfl,e⟩

include p in
theorem direct_bundle [Nontrivial R] [Nontrivial B] [Module.Finite R B] [Module.Free R B]
    {m : ℕ} (h : F.Bundle m) (W : (space R).Opens) :
    (directImage B F W).Bundle (m * Module.finrank R B) := by
  have hp (a : Point z W) : Module.Finite a.R ((directImage B F W).obj a) ∧
      Module.Projective a.R ((directImage B F W).obj a) := by
    haveI : Module.Finite (a.R ⊗[R] B) (F.obj (extended B a)) := h.finite (extended B a)
    haveI : Module.Projective (a.R ⊗[R] B) (F.obj (extended B a)) := h.proj (extended B a)
    exact Extension.finite_projective (R := R) (A := a.R) (B := B) (F.obj (extended B a))
  refine ⟨fun a => (hp a).1,fun a => (hp a).2,fun a t => ?_⟩
  haveI : Module.Finite (a.R ⊗[R] B) (F.obj (extended B a)) := h.finite (extended B a)
  haveI : Module.Projective (a.R ⊗[R] B) (F.obj (extended B a)) := h.proj (extended B a)
  obtain ⟨_,d,hd⟩ := extended_generated B p a
  exact Extension.transfer (A := a.R) (F.obj (extended B a)) hd (h.rank (extended B a)) t

include p in
theorem affine_bundle [Nontrivial R] (z : Representative (space R) n) (hn : 0 < n) :
    HasBundle z ⊤ := by
  obtain ⟨B,_,_,_,_,_,F,m,hm,h⟩ := finite_free_bundle p z hn
  exact ⟨directImage B F ⊤,m * Module.finrank R B,
    Nat.mul_pos hm ((Module.finrank_pos_iff_of_free R B).mpr inferInstance),
    direct_bundle B p F h ⊤⟩

end Principal

end Twist

end
end ConjectureE.Gabber
