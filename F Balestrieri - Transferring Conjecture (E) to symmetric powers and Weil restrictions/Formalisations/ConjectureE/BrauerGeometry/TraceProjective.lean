import ConjectureE.SymmetricModels.ProductGeometry
import ConjectureE.ComparisonTheory.EnlargeProjective
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! # Projectivity of ordered powers -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open ProjectiveSpace
variable {p : X ⟶ space k} {s : T ⟶ space k} {m : ℕ}

theorem ordered_projective_exists (hp : ProjectiveOver p) (m : ℕ) :
    ∃ (T : Scheme.{0}) (s : T ⟶ space k) (π : Fin (m+1) → (T ⟶ X)),
      Ordered.Product p s π ∧ ProjectiveOver s := by
  induction m with
  | zero =>
    refine ⟨X,p,fun _ => 𝟙 X,⟨fun _ => Category.id_comp _,?_⟩,hp⟩
    intro W q a h
    refine ⟨a 0,⟨h 0,fun j => (Category.comp_id _).trans (congrArg a (show (0 : Fin (0+1)) = j by omega))⟩,?_⟩
    exact fun b hb => (Category.comp_id _).symm.trans (hb.2 0)
  | succ m ih =>
    obtain ⟨U,u,π,h,hp'⟩ := ih
    let l := pullback.fst p u
    let r := pullback.snd p u
    let f : Fin (m+1+1) → (pullback p u ⟶ X) :=
      Fin.cons l (fun i => r ≫ π i)
    refine ⟨_,l ≫ p,f,⟨?_,?_⟩,ComparisonTheory.Enlarge.projective p u hp hp'⟩
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change (r ≫ π i) ≫ p = _
        rw [Category.assoc,h.over]
        exact pullback.condition.symm
    intro W q a ha
    let b := h.lift q (fun i => a i.succ) (fun i => ha i.succ)
    have hb : b ≫ u = q := h.lift_over ..
    let z := pullback.lift (a 0) b ((ha 0).trans hb.symm)
    have hl : z ≫ l = a 0 := pullback.lift_fst ..
    have hr : z ≫ r = b := pullback.lift_snd ..
    refine ⟨z,⟨by rw [← Category.assoc,hl,ha],?_⟩,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hl
      | succ i =>
        change z ≫ r ≫ π i = _
        rw [← Category.assoc,hr]
        exact h.lift_proj ..
    rintro w ⟨hw,he⟩
    apply pullback.hom_ext
    · exact (he 0).trans hl.symm
    rw [show z ≫ pullback.snd p u = b from hr]
    refine h.ext ?_ (fun i => ?_)
    · rw [Category.assoc,← pullback.condition,hb]
      exact hw
    rw [Category.assoc]
    exact (he i.succ).trans (h.lift_proj q (fun k => a k.succ) (fun k => ha k.succ) i).symm

theorem ordered_variety {π : Fin m → (T ⟶ X)} (h : Ordered.Product p s π)
    (hp : Variety p) (hm : 0 < m) : Variety s := by
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  obtain ⟨hs,hg⟩ := Symmetric.ordered_geometry h
  refine ⟨hs,?_,hg⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨U,u,f,l,hp'⟩ := ordered_projective_exists hp.projective m
  let a := l.lift s π h.over
  let b := h.lift u f l.over
  have ha : a ≫ u = s := l.lift_over ..
  have hb : b ≫ s = u := h.lift_over ..
  have he (i) : a ≫ f i = π i := l.lift_proj ..
  have hd (i) : b ≫ π i = f i := h.lift_proj ..
  haveI : IsIso a := ⟨b,h.ext (by rw [Category.assoc,hb,ha,Category.id_comp])
    (fun i => by rw [Category.assoc,hd,he,Category.id_comp]),
    l.ext (by rw [Category.assoc,ha,hb,Category.id_comp])
      (fun i => by rw [Category.assoc,he,hd,Category.id_comp])⟩
  rw [← ha]
  exact projective_finite u hp' a

end
end ConjectureE.BrauerGeometry.Trace
