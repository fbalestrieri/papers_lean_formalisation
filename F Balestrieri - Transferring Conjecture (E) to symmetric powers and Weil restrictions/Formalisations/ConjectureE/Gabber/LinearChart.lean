import ConjectureE.Gabber.AffineSummand
import ConjectureE.SheafLift.PairChart

/-! # Linear homogeneous forms on the projective charts -/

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

def form (c : k →+* R) (u : gr 1) : (Idx → R) →ₗ[R] R where
  toFun v := MvPolynomial.eval₂Hom c v u.val
  map_add' v w := by
    have hu : u.val ∈ MvPolynomial.homogeneousSubmodule Idx k 1 := u.property
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hu
    generalize u.val = f at hu ⊢
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; simp
    | zero => simp
    | add f g _ _ hf hg => rw [map_add,map_add,map_add,hf,hg]; abel
    | smul a f _ hf => rw [MvPolynomial.eval₂Hom_smul,hf,smul_add,
        MvPolynomial.eval₂Hom_smul,MvPolynomial.eval₂Hom_smul]
  map_smul' t v := by
    rw [RingHom.id_apply,smul_eq_mul,eval_scaled c v (t • v) t (fun _ => rfl) u.property,pow_one]

def constants (P : Probe X) : k →+* P.R :=
  (Spec.preimage (P.map ≫ j ≫ projectiveStructure k d)).hom

theorem form_natural {P Q : Probe X} (f : P.Map Q) (u : gr 1) (v : Idx → P.R) :
    f.hom (form (constants j P) u v) = form (constants j Q) u (f.hom ∘ v) := by
  have he : f.hom.comp (constants j P) = constants j Q := by
    have h : CommRingCat.ofHom (f.hom.comp (constants j P)) = CommRingCat.ofHom (constants j Q) := by
      apply Spec.map_injective
      change spec (f.hom.comp (constants j P)) = spec (constants j Q)
      rw [← spec_comp,show spec (constants j P) = P.map ≫ j ≫ _ from Spec.map_preimage _,
        show spec (constants j Q) = Q.map ≫ j ≫ _ from Spec.map_preimage _,← Category.assoc,f.comm]
    exact congrArg CommRingCat.Hom.hom h
  change f.hom (MvPolynomial.eval₂Hom _ v u.val) = MvPolynomial.eval₂Hom _ _ u.val
  rw [MvPolynomial.map_eval₂Hom,he]
  rfl

def patch (i : Idx) : X.Opens := j ⁻¹ᵁ Proj.basicOpen gr (MvPolynomial.X i)
def domain (u : gr 1) : X.Opens := j ⁻¹ᵁ Proj.basicOpen gr u.val

theorem cover (t : X) : ∃ i, t ∈ patch j i := by
  obtain ⟨i,x,hx⟩ := (standardCover k d).exists_eq (j t)
  refine ⟨i,?_⟩
  change j t ∈ (Proj.basicOpen gr (MvPolynomial.X i) : Set _)
  rw [← SheafLift.Projective.chart_range]
  exact ⟨x,hx⟩

theorem normal (P : Probe X) (i : Idx) (h : P.Inside (patch j i)) :
    ∃ (v : Idx → P.R) (e : v i = 1), P.map ≫ j = affinePoint (constants j P) v i e := by
  have h' : Set.range (P.map ≫ j) ⊆ Set.range (chartMap k i) := by
    rw [SheafLift.Projective.chart_range]
    rintro _ ⟨t,rfl⟩
    exact h t
  let f := Spec.preimage (IsOpenImmersion.lift (chartMap k i) (P.map ≫ j) h')
  have e : P.map ≫ j = affinePoint (f.hom.comp (chartConstants k i))
      (f.hom ∘ coordinate k i) i (by simp [coordinate_self]) := by
    rw [← affinePoint_natural (chartConstants k i) (coordinate k i) i (coordinate_self i) f.hom,
      universal_coordinate]
    change _ = Spec.map f ≫ chartMap k i
    rw [Spec.map_preimage,IsOpenImmersion.lift_fac]
  have he : f.hom.comp (chartConstants k i) = constants j P := by
    apply_fun fun r => spec r using (fun r s h => congrArg CommRingCat.Hom.hom (Spec.map_injective h))
    change spec (f.hom.comp (chartConstants k i)) = spec (constants j P)
    rw [show spec (constants j P) = P.map ≫ j ≫ _ from Spec.map_preimage _,
      ← Category.assoc,e,affinePoint_over]
  rw [he] at e
  exact ⟨_,_,e⟩

end ProjLine

end Twist

end
end ConjectureE.Gabber
