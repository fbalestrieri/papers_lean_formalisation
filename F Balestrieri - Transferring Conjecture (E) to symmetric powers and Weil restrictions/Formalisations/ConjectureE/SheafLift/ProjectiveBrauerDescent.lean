import ConjectureE.SheafLift.ProjectiveFibres
import ConjectureE.SheafLift.BoundaryIncrease

/-! # Descent of the cohomological Brauer group along projective-space fibrations -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.LowDegree
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open Projective Third
variable {k : Type} [Field k] [CharZero k] [IsIntegral Y]
    (p : Y ⟶ space k) [Smooth p] (f : X ⟶ Y)
    [Smooth f] [IsProper f] (h : ProjectiveFibres f) (hp : ProjectiveOver (f ≫ p))

include p hp h in
omit [Smooth p] in
theorem generic_adjustment (hn : 0 < n) (x : H X n 2) :
    ∃ (m : ℕ) (hm : 0 < m) (z : H X m 2), GenericZero f z ∧
      kummerBrauer X m hm z = kummerBrauer X n hn x := by
  let i := pullback.fst f (geomPoint Y)
  let a := i ≫ f ≫ p
  haveI : CharZero Y.functionField :=
    charZero_of_injective_ringHom (Spec.preimage (ChowFiniteOrder.genericMorphism Y ≫ p)).hom.injective
  haveI := power_epi a hn
  have he : kummerBrauer _ n hn (rootsPullback i n 2 x) = 0 :=
    (h _ (geomPoint Y)).brauer _
  obtain ⟨b,hb⟩ := Pic.of_kernel (rootsPullback i n 2 x) (congrArg Subtype.val he)
  obtain ⟨m,hm,t,ht⟩ := generic_multiple p f h hp b
  have hn' := Nat.mul_pos hn hm
  haveI := power_epi (f ≫ p) hn'
  haveI := power_epi a hn'
  refine ⟨n*m,hn',increase (dvd_mul_right n m) x - Pic.boundary (n*m) t,?_,?_⟩
  · change rootsPullback i (n*m) 2 _ = _
    rw [map_sub,increase_pull,← hb,increase_boundary,Pic.boundary_natural,ht,sub_self]
  · rw [map_sub,increase_brauer _ hn hn',boundary_brauer,sub_zero]

include p h hp in
theorem projective_surjective : Function.Surjective (brauerPullback f) := by
  haveI := h.integral
  intro b
  obtain ⟨n,hn,hb⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (Brauer.torsion b)
  obtain ⟨x,hx⟩ := kummer_lift_of_charZero X n (f ≫ p) hn b hb
  obtain ⟨m,hm,z,hz,he⟩ := generic_adjustment p f h hp hn x
  obtain ⟨w,rfl⟩ := descend p f h.simple hm z hz
  refine ⟨kummerBrauer Y m hm w,?_⟩
  rw [kummerBrauer_natural,he]
  exact Subtype.ext hx

open ZeroCycle

omit [IsIntegral Y] in
theorem projective_surjective_over [GeometricallyIntegral p]
    (h : ProjectiveFibres f) (hp : ProjectiveOver (f ≫ p)) :
    BrauerSurjectiveOver p f := by
  intro L _ _ _
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let g := extendMap L (f ≫ p) p f rfl
  have sq := (extendMap_square L (f ≫ p) p f rfl).flip
  haveI : Smooth g := MorphismProperty.of_isPullback sq ‹Smooth f›
  haveI : IsProper g := MorphismProperty.of_isPullback sq ‹IsProper f›
  haveI : IsIntegral (extended L p) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback p (toBase k L))
  apply projective_surjective (structureMap L p) g (h.change sq)
  obtain ⟨d,j,hj,he⟩ := hp
  obtain ⟨l,hl,e,-⟩ := ProjectiveSpace.embedding_extension (toBase k L) (f ≫ p) j he
  exact ⟨d,l,hl,e.trans (extendMap_snd L (f ≫ p) p f rfl).symm⟩

end
end ConjectureE.SheafLift.LowDegree
