import ConjectureE.BrauerGeometry.TensorUnits

/-! # Refining probes to charts of the tautological quotient -/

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

open OpenPair
namespace Veronese

variable {E : Twisted z ⊤ 1} {a b : Point z ⊤}

open Param BrauerGeometry.Image AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k]
    {D : Coordinates E} {f : Y ⟶ X}
open Weight

/-- Lift an affine point of the source along a refinement of the base
probe. The map on the source is again étale. -/
theorem refine_twist (U : Weight.Chart f z) (x : space U.U.R)
    (b : Point z ⊤) (i : Arrow U.a b)
    (h : spec U.r x ∈ Set.range (spec i.hom)) :
    ∃ (V : Weight.Chart f z) (g : Weight.Map U V) (w : space V.U.R),
      spec g.base.hom w = x ∧ V.a = b := by
  haveI : Etale (spec i.hom) :=
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom i.hom)).mpr i.base.etale
  obtain ⟨R,j,hj,u,w,hw,e⟩ := Refine.overlap (spec U.r) (spec i.hom) x h
  let V : Probe Y := ⟨R,j ≫ U.U.map⟩
  let r : b.R →+* V.R := (Spec.preimage u).hom
  let s : U.U.R →+* V.R := (Spec.preimage j).hom
  have hr : spec r = u := Spec.map_preimage _
  have hs : spec s = j := Spec.map_preimage _
  have hc : spec r ≫ b.P.map = V.map ≫ f := by
    rw [hr,← i.base.comm,← Category.assoc,← e,Category.assoc,U.comm,← Category.assoc]
  have he : s.comp U.r = r.comp i.hom := by
    apply spec_inj
    rw [← spec_comp,← spec_comp,hs,hr,e]
  exact ⟨⟨V,b,r,hc⟩,⟨⟨s,by rw [hs]⟩,i,he⟩,w,by change spec s w = x; rw [hs]; exact hw,rfl⟩

/-- It suffices to find normalized quotient coordinates after refining
only the source probe, once the two bundles have been trivialized. -/
theorem cover_of_frames
    (h : E.Bundle (m+1)) (q : Y ⟶ P k D.d)
    (onFrame : ∀ (V : Weight.Chart f z)
      (_ : Module.Basis (Fin (m+1)) V.a.R (E.obj V.a))
      (l : Module.Basis (Fin 1) V.a.R (D.L.obj V.a)), Full D (l 0) →
      ∀ w : space V.U.R, ∃ (R : Probe Y) (j : V.U.Map R) (u : space R.R),
        spec j.hom u = w ∧ Nonempty (Tag D m q (V.restrict j)))
    (U : Weight.Chart f z) (x : space U.U.R) :
    ∃ (V : Weight.Chart f z) (g : Weight.Map U V) (w : space V.U.R),
      spec g.base.hom w = x ∧ Nonempty (Tag D m q V) := by
  obtain ⟨C,i,y,hy⟩ := frame_near D h U.a (spec U.r x)
  obtain ⟨V,g,w,hw,e⟩ := refine_twist U x C.pt i ⟨y,hy⟩
  have hC : ∃ (_ : Module.Basis (Fin (m+1)) V.a.R (E.obj V.a))
      (l : Module.Basis (Fin 1) V.a.R (D.L.obj V.a)), Full D (l 0) := by
    rw [e]
    exact ⟨C.e,C.l,C.full⟩
  obtain ⟨b,l,hl⟩ := hC
  obtain ⟨R,j,u,hu,hT⟩ := onFrame V b l hl w
  refine ⟨V.restrict j,g.comp (Weight.Map.restrict V j),u,?_,hT⟩
  change spec (j.hom.comp g.base.hom) u = x
  rw [← spec_comp, Scheme.Hom.comp_apply,hu,hw]

/-- The projective point of a unimodular vector on a chart on which
one of its coordinates is invertible. It suffices to check coordinates
on local test rings. -/
theorem shows_of_local {d : ℕ} (c : k →+* R) (v : Fin (d+1) → R)
    {q : space R ⟶ P k d} (j : Fin (d+1)) (h : IsUnit (v j))
    (e : ∀ (T : Type) [CommRing T] [IsLocalRing T] (g : R →+* T),
      Shows (g.comp c) (g ∘ v) (spec g ≫ q)) : Shows c v q := by
  obtain ⟨p,hp⟩ := shows_exists c j h
  have he : p = q := by
    apply local_ext
    intro T _ _ a
    let g := (Spec.preimage a).hom
    have hg : spec g = a := Spec.map_preimage _
    rw [← hg]
    exact (hp.change g).unique (e T g)
  exact he ▸ hp

/-- Pull a full relative Veronese presentation to a basic open on which
the chosen image coordinate is invertible. -/
theorem display_away {d : ℕ} {F : Fin (d+1) → MvPolynomial (Fin (m+1)) R}
    {p : space S ⟶ P k m} {q : space S ⟶ P k d}
    {σ : R →+* S} (e : Param.Veronese.Displays F (spec σ) p q)
    {c : k →+* S} {v : Fin (m+1) → S} (hv : Shows c v p)
    (j : Fin (d+1)) (h : IsUnit (Param.Veronese.values F σ v j)) :
    Shows c (Param.Veronese.values F σ v) q := by
  apply shows_of_local c _ j h
  intro T _ _ g
  have hq := e T (spec g) (g.comp σ) (g.comp c) (g ∘ v) (spec_comp ..) (hv.change g)
  rwa [← Param.Veronese.values_comp] at hq

end Veronese
end Twist
end
end ConjectureE.Gabber
