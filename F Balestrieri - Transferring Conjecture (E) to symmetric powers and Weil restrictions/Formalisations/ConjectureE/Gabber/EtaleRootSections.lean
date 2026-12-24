import ConjectureE.Gabber.FiniteFreeRoots
import ConjectureE.SheafLift.TrivialOnTests

/-! # Standard étale covers split locally after a finite free extension -/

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
open CurveMap CurveMap.Plane
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open Polynomial

theorem AllRoots.lift {f : R →+* S} {p : R[X]} (h : AllRoots f p)
    {K : Type} [Field K] (g : S →+* K) (e : AdjoinRoot p →+* K)
    (he : e.comp (AdjoinRoot.of p) = g.comp f) :
    ∃ b : AdjoinRoot p →+* S, b.comp (AdjoinRoot.of p) = f ∧ g.comp b = e := by
  have hx : p.eval₂ (g.comp f) (e (AdjoinRoot.root p)) = 0 := by
    rw [← he,← eval₂_map,eval₂_at_apply,eval_map,AdjoinRoot.eval₂_root,map_zero]
  obtain ⟨x,hx,ex⟩ := h K g _ hx
  let b := AdjoinRoot.lift f x hx
  have hb : b.comp (AdjoinRoot.of p) = f := RingHom.ext fun _ => AdjoinRoot.lift_of hx
  refine ⟨b,hb,AdjoinRoot.ringHom_ext ?_ ?_⟩
  · rw [RingHom.comp_assoc,hb,he]
  · exact (congrArg g (AdjoinRoot.lift_root hx)).trans ex

theorem AllRoots.section {f : R →+* S} {p : R[X]} (h : AllRoots f p)
    (x : space S) (y : space (AdjoinRoot p)) (he : spec f x = spec (AdjoinRoot.of p) y) :
    ∃ b : space S ⟶ space (AdjoinRoot p), b ≫ spec (AdjoinRoot.of p) = spec f ∧ b x = y := by
  let q := spec (AdjoinRoot.of p)
  let W := pullback (spec f) q
  obtain ⟨w,hw,hy⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback (spec f) q) x y he
  let i := W.fromSpecResidueField w
  let g := (Spec.preimage (i ≫ pullback.fst (spec f) q)).hom
  let e := (Spec.preimage (i ≫ pullback.snd (spec f) q)).hom
  have hg : spec g = i ≫ pullback.fst (spec f) q := Spec.map_preimage _
  have ha : spec e = i ≫ pullback.snd (spec f) q := Spec.map_preimage _
  have hb : e.comp (AdjoinRoot.of p) = g.comp f := by
    apply_fun fun d => spec d
    · dsimp only
      rw [← spec_comp _ e,← spec_comp _ g,hg,ha,Category.assoc,Category.assoc]
      exact congrArg (i ≫ ·) (pullback.condition (f := spec f) (g := q)).symm
    · exact fun _ _ H => congrArg CommRingCat.Hom.hom (Spec.map_injective H)
  obtain ⟨b,eb,ea⟩ := h.lift g e hb
  refine ⟨spec b,by rw [spec_comp,eb],?_⟩
  let t := IsLocalRing.closedPoint (W.residueField w)
  have heq : spec g ≫ spec b = spec e := by rw [spec_comp,ea]
  rw [hg,ha,Category.assoc] at heq
  have H := congrArg (fun j => j t) heq
  simp only [Scheme.Hom.comp_apply] at H
  have hw' : i t = w := W.fromSpecResidueField_apply _ _
  erw [hw'] at H
  exact (congrArg (spec b) hw.symm).trans (H.trans hy)

theorem local_section [Algebra R A] (P : StandardEtalePresentation R A)
    {f : R →+* S} (h : AllRoots f P.f)
    (x : space S) (hx : spec f x ∈ Set.range (spec (algebraMap R A))) :
    ∃ (U : (space S).Opens) (_ : x ∈ U) (l : (U : Scheme) ⟶ space A),
      l ≫ spec (algebraMap R A) = U.ι ≫ spec f := by
  obtain ⟨y,hy⟩ := hx
  let j := spec (openMap P)
  haveI : IsOpenImmersion j := openMap_open P
  let q := spec (AdjoinRoot.of P.f)
  have hj : j ≫ q = spec (algebraMap R A) := by
    exact (spec_comp _ _).trans (congrArg spec (openMap_base P))
  obtain ⟨b,hb,hx⟩ := h.section x (j y) (by rw [← Scheme.Hom.comp_apply,hj,hy])
  let U := b ⁻¹ᵁ j.opensRange
  have hl : Set.range ⇑(U.ι ≫ b) ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    exact Scheme.Hom.mem_opensRange.mp z.property
  refine ⟨U,Scheme.Hom.mem_opensRange.mpr ⟨y,hx.symm⟩,IsOpenImmersion.lift j (U.ι ≫ b) hl,?_⟩
  rw [← hj,← Category.assoc,IsOpenImmersion.lift_fac,Category.assoc,hb]

end
end ConjectureE.Gabber
