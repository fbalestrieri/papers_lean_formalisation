import ConjectureE.BrauerGeometry.TensorRefine

/-! # The tautological quotient over the descended projective space -/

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

/-- Any affine chart of the source can be refined near a point so the
given projective map has a normalized coordinate. -/
theorem normalize_source (U : Probe Y) (p : space U.R ⟶ P k m) (x : space U.R) :
    ∃ (V : Probe Y) (g : U.Map V) (w : space V.R) (c : k →+* V.R) (v : Fin (m+1) → V.R),
      spec g.hom w = x ∧ Normal c v (spec g.hom ≫ p) := by
  obtain ⟨C,hC⟩ := ProjectiveSpace.coordinate_cover p
  obtain ⟨i,w,hw⟩ := C.openCover.exists_eq x
  obtain ⟨c,v,j,hj,he⟩ := hC i
  let V : Probe Y := ⟨C.X i,C.f i ≫ U.map⟩
  let a := (Spec.preimage (C.f i)).hom
  have ha : spec a = C.f i := Spec.map_preimage _
  let g : U.Map V := ⟨a,by rw [ha]⟩
  exact ⟨V,g,w,c,v,by change spec a w = x; rw [ha]; exact hw,
    j,hj,by change spec a ≫ p = _; rw [ha]; exact he⟩

/-- After a further basic open the evaluated tuple has an invertible
entry. These are simultaneous coordinates of the two projective maps. -/
theorem display_coordinates {d : ℕ} (U : Probe Y) {σ : R →+* U.R}
    {F : Fin (d+1) → MvPolynomial (Fin (m+1)) R} (H : Param.Veronese.Family F n)
    {p : space U.R ⟶ P k m} {q : space U.R ⟶ P k d}
    (e : Param.Veronese.Displays F (spec σ) p q) (x : space U.R) :
    ∃ (V : Probe Y) (g : U.Map V) (w : space V.R) (c : k →+* V.R) (v : Fin (m+1) → V.R),
      spec g.hom w = x ∧ (∃ i, v i = 1) ∧
        Shows c (Param.Veronese.values F (g.hom.comp σ) v) (spec g.hom ≫ q) := by
  obtain ⟨V,g,u,c,v,hu,hv⟩ := normalize_source U p x
  have hvs := hv.shows
  obtain ⟨i,hi,-⟩ := hv
  obtain ⟨j,hj⟩ := H.covers (g.hom.comp σ) v hi u
  let z := Param.Veronese.values F (g.hom.comp σ) v j
  let T := Left z
  let a := algebraMap V.R T
  obtain ⟨w,hw⟩ : u ∈ Set.range (PrimeSpectrum.comap a) := by
    rw [PrimeSpectrum.localization_away_comap_range T z]
    exact hj
  let g' := g.thenMap (V.inc T)
  refine ⟨V.refine T,g',w,a.comp c,a ∘ v,?_,⟨i,by simp [hi]⟩,?_⟩
  · change spec (a.comp g.hom) w = x
    rw [← spec_comp,Scheme.Hom.comp_apply]
    exact (congrArg (spec g.hom) hw).trans hu
  have he := e.pull (spec g'.hom)
  rw [spec_comp] at he
  apply display_away he _ j
  · change IsUnit (Param.Veronese.values F (a.comp (g.hom.comp σ)) (a ∘ v) j)
    rw [← Param.Veronese.values_comp]
    exact IsLocalization.Away.algebraMap_isUnit z
  · change Shows _ _ (spec (a.comp g.hom) ≫ p)
    rw [← spec_comp,Category.assoc]
    exact hvs.change a

variable {p : X ⟶ space k} {j : Y ⟶ overP p D.d} {hn : 0 < n}

/-- On each frame, the local lift into projective space exhibits the
tautological linear form on a neighbourhood of a given point. -/
theorem tags_on_frame
    (hr : ∀ C : Frame D m, (C.chart p hn).Realizes j)
    (V : Weight.Chart (j ≫ first p D.d) z)
    (e : Module.Basis (Fin (m+1)) V.a.R (E.obj V.a))
    (l : Module.Basis (Fin 1) V.a.R (D.L.obj V.a)) (hl : Full D (l 0))
    (w : space V.U.R) :
    ∃ (R : Probe Y) (g : V.U.Map R) (u : space R.R),
      spec g.hom u = w ∧ Nonempty (Tag D m (j ≫ second p D.d) (V.restrict g)) := by
  let C : Frame D m := ⟨V.a,e,l,hl⟩
  obtain ⟨a,hs,ha⟩ := hr C
  let y := hs.lift V.U.map (spec V.r) V.comm.symm
  have h₁ : y ≫ first (spec (C.fieldMap p)) m = spec V.r := hs.lift_snd ..
  have h₂ : y ≫ (C.chart p hn).embedding ≫ second (spec (C.fieldMap p)) D.d =
      V.U.map ≫ j ≫ second p D.d := by
    have hy : y ≫ a = V.U.map := hs.lift_fst ..
    rw [← hy,Category.assoc,← Category.assoc a,ha,BrauerGeometry.Image.Chart.map,
      BrauerGeometry.Image.Chart.ambient,Category.assoc,change_second]
    rfl
  have H := C.full.family C.e hn
  have hd := (H.embedding_displays (C.fieldMap p)).pull y
  rw [h₁,show y ≫ H.embedding (C.fieldMap p) ≫ second (spec (C.fieldMap p)) D.d = _
    from h₂] at hd
  obtain ⟨R,g,u,c,v,hu,⟨i,hi⟩,hv⟩ := display_coordinates V.U H hd w
  refine ⟨R,g,u,hu,⟨e,l,hl,evalBasis e (g.hom.comp V.r) v,i,?_,c,?_⟩⟩
  · exact (evalBasis_eq e _ _ i).trans hi
  rw [← Category.assoc,g.comm] at hv
  have he : Param.Veronese.values (forms D (l 0) e) (g.hom.comp V.r) v =
      values D (l 0) (evalBasis e (g.hom.comp V.r) v) :=
    funext (eval_forms_basis D (l 0) e _ v)
  change Shows c (Param.Veronese.values (forms D (l 0) e) _ _) _ at hv
  rw [he] at hv
  exact hv

/-- On the projective splitting scheme, the tautological quotient has
weight one and hence kills the original Brauer class. -/
theorem kills (h : E.Bundle (m+1)) (hr : ∀ C : Frame D m, (C.chart p hn).Realizes j) :
    brauerPullback (j ≫ first p D.d) (kummerBrauer X n hn (classOf.{0} z)) = 0 := by
  apply (Weight.vanish_iff _ _ hn).mpr
  exact ⟨Tag.trivialization hn D m (j ≫ second p D.d)
    (cover_of_frames h _ (tags_on_frame hr))⟩

end Veronese
end Twist
end
end ConjectureE.Gabber
