import ConjectureE.SheafLift.FibreSections

/-! # Cyclic characters of the fundamental group as Kummer cocycles -/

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
variable {X : Scheme.{0}} {U V W : X.Etale} {k Ω : Type} [Field k] [Field Ω]
    {η : space Ω ⟶ X} {n : ℕ}

theorem marked_at (p : X ⟶ space k) [Smooth p] [QuasiCompact p] [IsFinite U.hom]
    (x : Fibre U η) : ∃ t : Marked U η, image t.j t.x = x := by
  haveI := U.prop
  obtain ⟨O,hO,hi,hc⟩ := integral_neighbourhood (U.hom ≫ p) x.val
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (O.ι ≫ U.hom) (by infer_instance)
  haveI : IsFinite V.hom := inferInstanceAs (IsFinite (O.ι ≫ U.hom))
  haveI : IsIntegral V.left := hi
  let j : V ⟶ U := MorphismProperty.Over.homMk O.ι rfl
  let a := IsOpenImmersion.lift O.ι x.val hO
  have he : a ≫ O.ι = x.val := IsOpenImmersion.lift_fac ..
  have ha : a ≫ V.hom = η := by
    change a ≫ O.ι ≫ U.hom = _
    rw [← Category.assoc,he,x.property]
  exact ⟨⟨V,j,⟨a,ha⟩⟩,Subtype.ext he⟩

theorem label_function [IsIntegral X] [IsAlgClosed Ω] [IsIntegral U.left] [IsFinite U.hom]
    (ρ : Fundamental η →* Label n) (x : Fibre U η)
    (hx : ∀ g, onFibre (coverOf U) g x = x → g ∈ ρ.ker) :
    ∃ f : Fibre U η → Label n, ∀ g y, f (onFibre (coverOf U) g y) = ρ g * f y := by
  haveI : IsIntegral (coverOf U).X := ‹IsIntegral U.left›
  choose t ht using EtaleScheme.transitive (coverOf U) x
  have e (g : Fundamental η) (y : Fibre U η) (h : onFibre (coverOf U) g x = y) : ρ g = ρ (t y) := by
    have H := hx ((t y)⁻¹ * g) (by
      rw [map_mul,Equiv.Perm.mul_apply,h.trans (ht y).symm]
      rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl)
    rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at H
    exact H.symm
  refine ⟨fun y => ρ (t y),fun g y => ?_⟩
  exact (e (g * t y) _ (by rw [map_mul,Equiv.Perm.mul_apply,ht])).symm.trans (map_mul ρ g (t y))

def delta (a b : W ⟶ U) (f : Fibre U η → Label n) (t : Fibre W η) :=
  f (image a t) / f (image b t)

theorem invariant_delta [IsFinite U.hom] [IsFinite W.hom] (a b : W ⟶ U)
    (ρ : Fundamental η →* Label n) (f : Fibre U η → Label n)
    (hf : ∀ g y, f (onFibre (coverOf U) g y) = ρ g * f y) :
    Invariant (delta a b f) := by
  have he (j : W ⟶ U) (g : Fundamental η) (x : Fibre W η) :
      image j (onFibre (coverOf W) g x) = onFibre (coverOf U) g (image j x) :=
    (onFibre_naturality (C := coverOf W) (D := coverOf U)
      ⟨j.left,MorphismProperty.Over.w _⟩ x g).symm
  intro g x
  unfold delta
  rw [he,he,hf,hf,mul_div_mul_left_eq_div]

theorem delta_cocycle [IsIntegral X] [IsAlgClosed Ω] [NeZero n] [IsFinite U.hom]
    (p : X ⟶ space k) [Smooth p] [QuasiCompact p] {ζ : k} (h : IsPrimitiveRoot ζ n)
    (l : U ⟶ Brauer.topTest X) (f : Fibre U η → Label n)
    (d : Sec (rootsOfUnity X n) (pullback l l))
    (hd : ∀ i : Marked (pullback l l) η, res _ i.j d =
      shift p h (delta (pullback.fst l l) (pullback.snd l l) f (image i.j i.x)) i.T) :
    Edges.Cocycle (pullback.fst l l) (pullback.snd l l) d := by
  let a := pullback.fst l l
  let b := pullback.snd l l
  let L := pullback.fst b a
  let R := pullback.snd b a
  let M := pullback.lift (L ≫ a) (R ≫ b) ((Brauer.terminalTest _).hom_ext _ _ :
    (L ≫ a) ≫ l = (R ≫ b) ≫ l)
  have he : Edges.Spans a b L R M := by
    intro V x y z h₁ h₂ h₃
    refine ⟨pullback.lift x y h₁,pullback.lift_fst ..,pullback.lift_snd ..,?_⟩
    apply pullback.hom_ext
    · simp only [M,L,a,Category.assoc,pullback.lift_fst,pullback.lift_fst_assoc]
      exact h₂
    · simp only [M,R,b,Category.assoc,pullback.lift_snd,pullback.lift_snd_assoc]
      exact h₃
  apply he.cocycle
  haveI : IsFinite (Brauer.topTest X).hom := inferInstanceAs (IsFinite (𝟙 X))
  haveI : IsFinite (pullback l l).hom := finite_pullback l l
  haveI : IsFinite (pullback b a).hom := finite_pullback b a
  apply eq_cover _ (marked_cover p (pullback b a) η)
  intro i
  have hv (r : pullback b a ⟶ pullback l l) :
      res _ i.j (res _ r d) = shift p h (delta a b f (image r (image i.j i.x))) i.T := by
    rw [res_comp,← image_comp]
    exact hd ⟨i.T,i.j ≫ r,i.x⟩
  have e₁ : L ≫ b = R ≫ a := pullback.condition
  have e₂ : M ≫ a = L ≫ a := pullback.lift_fst ..
  have e₃ : M ≫ b = R ≫ b := pullback.lift_snd ..
  rw [map_add,hv,hv,hv,← shift_mul]
  unfold delta
  simp only [← image_comp,Category.assoc,e₁,e₂,e₃,div_mul_div_cancel]

end Cyclic

end
end ConjectureE.SheafLift
