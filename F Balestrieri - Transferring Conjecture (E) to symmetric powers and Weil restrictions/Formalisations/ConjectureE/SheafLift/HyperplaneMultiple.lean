import ConjectureE.SheafLift.TrivialHyperplane
import ConjectureE.SheafLift.FiniteProductKummer

/-! # Restriction to a projective fibre up to integer multiples -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Projective
open ProjectiveSpace ConjectureEGeometry.AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]

def Like (L : Type) [Field L] (X : Scheme.{0}) := ∃ m : ℕ, Nonempty (X ≅ P L m)

theorem Like.brauer (h : Like L X) (b : Brauer.Br X) : b = 0 := by
  obtain ⟨m,⟨e⟩⟩ := h
  have he := brauerPullback_section e.inv e.hom e.hom_inv_id
  have H := DFunLike.congr_fun he b
  rw [AddMonoidHom.comp_apply,projective_brauer (brauerPullback e.inv b),map_zero,AddMonoidHom.id_apply] at H
  exact H.symm

theorem Like.cyclic (h : Like L X) : ∃ x : Pic.H X, ∀ b : Pic.H X, ∃ n : ℤ, b = n • x := by
  obtain ⟨m,⟨e⟩⟩ := h
  obtain ⟨z,D,hD⟩ := hyperplane L m
  refine ⟨cohomologicalPullback e.hom 1 (Pic.cls z),fun b => ?_⟩
  obtain ⟨n,hn⟩ := generated hD (cohomologicalPullback e.inv 1 b)
  refine ⟨n,?_⟩
  rw [← map_zsmul,← hn,← cohomologicalPullback_comp,e.hom_inv_id,cohomologicalPullback_id]

theorem Like.multiple (h : Like L X) {a : Pic.H X} (ha : a ≠ 0) (b : Pic.H X) :
    ∃ (m : ℕ) (_ : 0 < m) (r : ℤ), m • b = r • a := by
  obtain ⟨x,hx⟩ := h.cyclic
  obtain ⟨n,rfl⟩ := hx a
  obtain ⟨t,rfl⟩ := hx b
  have hn : n ≠ 0 := fun h => ha (by rw [h,zero_smul])
  obtain ⟨u,hu⟩ := Int.dvd_natAbs.mpr (dvd_refl n)
  refine ⟨n.natAbs,Int.natAbs_pos.mpr hn,u*t,?_⟩
  rw [← natCast_zsmul,hu,← mul_smul,← mul_smul]
  exact congrArg (· • x) (by ring)

variable {z : Pic.Rep (P k d)} {D : Frames z} {f : X ⟶ P k d}
    (p : X ⟶ space L) [Smooth p] [IsProper p] [GeometricallyIntegral p]

theorem hyper_multiple (hp : Like L X) (hD : Hyper D)
    {t : space L ⟶ space k} (ht : f ≫ projectiveStructure k d = p ≫ t)
    (h : ∀ a : X ⟶ X, a ≫ f = f → a ≫ p = p → a = 𝟙 X)
    (b : Pic.H X) :
    ∃ (m : ℕ) (_ : 0 < m) (r : ℤ), m • b = r • cohomologicalPullback f 1 (Pic.cls z) := by
  by_cases e : cohomologicalPullback f 1 (Pic.cls z) = 0
  · obtain ⟨s,hs⟩ := RootTrace.has_point p
    have hc := constant_map p hD e s hs ht
    have he := h (p ≫ s) ((Category.assoc ..).trans hc.symm)
      (by rw [Category.assoc,hs,Category.comp_id])
    refine ⟨1,Nat.one_pos,0,?_⟩
    rw [one_smul,zero_smul]
    exact ((field_vanish L).of_retract p s he).1 b
  exact hp.multiple e b

end
end ConjectureE.SheafLift.Projective
