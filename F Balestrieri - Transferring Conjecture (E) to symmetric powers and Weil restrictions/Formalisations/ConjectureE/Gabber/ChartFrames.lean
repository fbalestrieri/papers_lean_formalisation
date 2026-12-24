import ConjectureE.Gabber.LinearChart

/-! # Affine frames and vanishing of a homogeneous coordinate -/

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

namespace ProjLine
open ProjectiveSpace AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ} (j : X ⟶ Proj (projGrading k d))
local notation "gr" => projGrading k d
local notation "Idx" => Fin (d+1)

variable {P Q : Probe X} {i l : Fin (d+1)}

def frame (h : P.Inside (patch j i)) : Idx → P.R := (normal j P i h).choose

theorem frame_self (h : P.Inside (patch j i)) : frame j h i = 1 :=
  (normal j P i h).choose_spec.choose

theorem framed (h : P.Inside (patch j i)) :
    P.map ≫ j = affinePoint (constants j P) (frame j h) i (frame_self j h) :=
  (normal j P i h).choose_spec.choose_spec

theorem frame_nat (f : P.Map Q) (h : P.Inside (patch j i)) (m : Idx) :
    f.hom (frame j h m) = frame j (h.restrict f) m := by
  apply congrFun (ProjectiveSpace.affinePoint_injective
    (c := f.hom.comp (constants j P)) (d := constants j Q)
    (v := f.hom ∘ frame j h) (w := frame j (h.restrict f)) (i := i)
    (hi := by simp [frame_self]) (hj := frame_self _ _) ?_) m
  rw [← framed,← affinePoint_natural (constants j P) _ i (frame_self j h),
    ← framed,← Category.assoc]
  exact congrArg (· ≫ j) f.comm

theorem frame_change (h : P.Inside (patch j i)) (g : P.Inside (patch j l)) (m : Idx) :
    frame j h m = frame j h l * frame j g m :=
  affinePoint_scale ((framed j g).symm.trans (framed j h)) m

theorem frame_domain (h : P.Inside (patch j i)) (u : gr 1) :
    P.Inside (domain j u) ↔ IsUnit (form (constants j P) u (frame j h)) := by
  change (∀ t, t ∈ ((P.map ≫ j) ⁻¹ᵁ Proj.basicOpen gr u.val)) ↔ _
  rw [framed j h,affinePoint_homogeneous _ _ _ _ Nat.zero_lt_one u.property]
  change (∀ t : PrimeSpectrum P.R, form (constants j P) u (frame j h) ∉ t.asIdeal) ↔ _
  constructor
  · intro hm
    rw [← Ideal.span_singleton_eq_top]
    by_contra hn
    obtain ⟨q,hq,hl⟩ := Ideal.exists_le_maximal _ hn
    exact hm ⟨q,hq.isPrime⟩ (hl (Ideal.subset_span (Set.mem_singleton _)))
  · intro hu t ht
    exact t.isPrime.ne_top (t.asIdeal.eq_top_of_isUnit_mem ht hu)

end ProjLine

end Twist

end
end ConjectureE.Gabber
