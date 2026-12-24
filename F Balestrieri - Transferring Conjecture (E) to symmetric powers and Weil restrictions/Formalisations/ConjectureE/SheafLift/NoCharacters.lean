import ConjectureE.SheafLift.FibreCharacters
import ConjectureE.SheafLift.FirstCocycles

/-! # The geometric fundamental group has no nontrivial cyclic quotients -/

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

namespace Cyclic
open EtaleScheme
variable {X : Scheme.{0}} {U : X.Etale} {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω]
    {η : space Ω ⟶ X} {n : ℕ} [NeZero n] (p : X ⟶ space k) [Smooth p] [QuasiCompact p]
    {ζ : k} (h : IsPrimitiveRoot ζ n)

omit [IsAlgClosed Ω] in
theorem pair_fibre (x y : Fibre U η) :
    ∃ t : Fibre (pullback (toTop U) (toTop U)) η,
      image (pullback.fst (toTop U) (toTop U)) t = x ∧
      image (pullback.snd (toTop U) (toTop U)) t = y := by
  let S := left_square (toTop U) (toTop U)
  have he : x.val ≫ (toTop U).left = y.val ≫ (toTop U).left :=
    x.property.trans y.property.symm
  let t := S.lift _ _ he
  have ht : t ≫ (pullback (toTop U) (toTop U)).hom = η := by
    rw [← MorphismProperty.Over.w (pullback.fst _ _),← Category.assoc]
    exact (congrArg (· ≫ U.hom) (S.lift_fst _ _ he)).trans x.property
  exact ⟨⟨t,ht⟩,Subtype.ext (S.lift_fst ..),Subtype.ext (S.lift_snd ..)⟩

include p h in
theorem label_constant [IsIntegral X] [IsIntegral U.left] [IsFinite U.hom]
    (hz : Subsingleton (Sheaf.H.{0} (rootsOfUnity X n) 1))
    (ρ : Fundamental η →* Label n) (f : Fibre U η → Label n)
    (hf : ∀ g y, f (onFibre (coverOf U) g y) = ρ g * f y) (x y : Fibre U η) : f x = f y := by
  let l := toTop U
  haveI : IsFinite (Brauer.topTest X).hom := inferInstanceAs (IsFinite (𝟙 X))
  haveI : IsFinite (pullback l l).hom := finite_pullback l l
  haveI : Nonempty (coverOf U).X := inferInstanceAs (Nonempty U.left)
  haveI : Surjective l.left := (coverOf U).onto
  let a := pullback.fst l l
  let b := pullback.snd l l
  obtain ⟨d,hd⟩ := invariant_section p h (delta a b f) (invariant_delta a b ρ f hf)
  have he := cocycle_zero p h hz l d (delta_cocycle p h l f d hd)
  obtain ⟨t,ht,ht'⟩ := pair_fibre x y
  obtain ⟨i,hi⟩ := marked_at p t
  have H := hd i
  rw [he,map_zero,hi,delta] at H
  have h₁ : image a t = x := ht
  have h₂ : image b t = y := ht'
  rw [h₁,h₂,← shift_one p h] at H
  exact div_eq_one.mp (shift_injective p h i.T H.symm)

include p h in
theorem no_character [IsIntegral X] (hz : Subsingleton (Sheaf.H.{0} (rootsOfUnity X n) 1))
    (ρ : Fundamental η →* Label n) (ho : IsOpen (ρ.ker : Set (Fundamental η))) : ρ = 1 := by
  obtain ⟨C,x,hi,hx⟩ := integral_detection p ho ρ.ker.one_mem
  let T : X.Etale := MorphismProperty.Over.mk ⊤ C.p C.etale
  haveI : IsIntegral T.left := hi
  haveI : IsFinite T.hom := C.finite
  obtain ⟨f,hf⟩ := label_function (U := T) ρ x hx
  refine MonoidHom.ext fun g => ?_
  have H := label_constant (U := T) p h hz ρ f hf (onFibre (coverOf T) g x) x
  rw [hf] at H
  exact mul_right_cancel (H.trans (one_mul _).symm)

end Cyclic

end
end ConjectureE.SheafLift
