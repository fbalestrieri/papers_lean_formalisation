import ConjectureE.Gabber.AttachedModule

/-! # Integral power corrections on affine opens of finite type -/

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
namespace Window
variable (U : Window W) (M : Type) [AddCommGroup M] [Module U.R M]

variable {k : Type} [Field k] (p : X ⟶ space k) [LocallyOfFiniteType p]

include p in
theorem generated : ∃ (_ : Algebra k U.R) (d : ℕ), Generated k U.R d := by
  let f := Spec.preimage (U.P.map ≫ p)
  letI : Algebra k U.R := f.hom.toAlgebra
  haveI : Algebra.FiniteType k U.R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := f)).mp
      (by rw [show Spec.map f = U.P.map ≫ p from Spec.map_preimage _]; infer_instance))
  obtain ⟨s,e⟩ := Algebra.FiniteType.out (R := k) (A := U.R)
  exact ⟨inferInstance,s.card,s,le_rfl,e⟩

variable [Infinite k] {m : ℕ}

include p in
theorem correct (L : FinProj U.R) (hl : L.HasRank m) (hm : 0 < m) (hn : 0 < n) :
    ∃ (B : FinProj U.R) (t : ℕ), 0 < t ∧ B.HasRank t ∧
      Module.Free U.R (L.tensor (B.power n)) := by
  obtain ⟨_,d,hd⟩ := U.generated p
  rcases subsingleton_or_nontrivial U.R with h|h
  · haveI := h
    let B := pack U.R U.R
    haveI := Module.subsingleton U.R (L.tensor (B.power n))
    exact ⟨B,1,one_pos,fun x => (not_nontrivial U.R x.nontrivial).elim,
      Module.Free.of_subsingleton _ _⟩
  · exact FinProj.normalise hd hl hm hn

include p in
theorem make_free (L : FinProj U.R) (hl : L.HasRank m) (hm : 0 < m) (hn : 0 < n)
    (h : Module.Free U.R (L.power n)) :
    ∃ i : ℕ, 0 < i ∧ Module.Free U.R (L.copies i) := by
  obtain ⟨_,d,hd⟩ := U.generated p
  rcases subsingleton_or_nontrivial U.R with he|he
  · haveI := he
    haveI := Module.subsingleton U.R (L.copies 1)
    exact ⟨1,one_pos,Module.Free.of_subsingleton _ _⟩
  · exact FinProj.free_copies hd hl hm hn h

end Window

end Twist

end
end ConjectureE.Gabber
