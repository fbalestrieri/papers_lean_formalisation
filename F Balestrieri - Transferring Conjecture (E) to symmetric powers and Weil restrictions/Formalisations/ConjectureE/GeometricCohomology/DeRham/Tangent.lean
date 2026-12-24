import ConjectureE.GeometricCohomology.DeRham.CoordinateImmersion
import ConjectureE.GeometricCohomology.DeRham.Pullback

/-! # Closed immersions have injective complex differentials -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open CategoryTheory.Limits Module

open Lefschetz.Analytic DeRham
open scoped ContDiff
variable {X Y : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField} {m n : ℕ}

variable {a : SmoothAtlas p n} {b : SmoothAtlas q m}
    (i : Y ⟶ X) [IsClosedImmersion i] (hi : i ≫ p = q)
open Submanifold

theorem closed_immersive [hp : SmoothOfRelativeDimension n p] [hq : SmoothOfRelativeDimension m q]
    (ha : CompatibleAtlas a) (hb : CompatibleAtlas b) (v : Pt q) :
    ImmersiveAt a b (analyticMap i hi) v := by
  obtain ⟨A,_,j,hj,x,s,_,hx,⟨C⟩⟩ := standard_chart_at (m := n) (overMap i hi v)
  have he : morphism v ≫ i = sp x.toRingHom ≫ j :=
    congrArg morphism hx.symm
  let a := pullback.fst i j
  let b := pullback.snd i j
  let u := pullback.lift (morphism v) (sp x.toRingHom) he
  let v' : Pt (a ≫ q) := ⟨u,by
    change u ≫ a ≫ q = _
    rw [← Category.assoc,show u ≫ a = morphism v from pullback.lift_fst ..]
    exact v.property⟩
  haveI : SmoothOfRelativeDimension m (a ≫ q) :=
    IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension m) hq a
  obtain ⟨B,_,l,hl,y,t,_,hy,⟨D⟩⟩ := standard_chart_at (m := m) v'
  let k := l ≫ a
  have hk : k ≫ q = sp (algebraMap ℂ B) := by rw [Category.assoc]; exact hl
  have hv : point k hk y = v := by
    apply Subtype.ext
    have hu' : sp y.toRingHom ≫ l = u := congrArg morphism hy
    change sp y.toRingHom ≫ l ≫ a = morphism v
    rw [← Category.assoc,hu']
    exact pullback.lift_fst ..
  obtain ⟨g,hg⟩ := sp_surjective (A := A) (B := B) (l ≫ b)
  have hki : k ≫ i = sp g ≫ j := by
    rw [hg,Category.assoc,Category.assoc]
    exact congrArg (l ≫ ·) pullback.condition
  have hc : g.comp (algebraMap ℂ A) = algebraMap ℂ B := by
    apply sp_inj
    rw [← sp_comp,← hj,← Category.assoc,← hki,Category.assoc,hi,hk]
  let f : A →ₐ[ℂ] B := ⟨g,DFunLike.congr_fun hc⟩
  haveI : Mono (sp f.toRingHom) := mono_of_mono_fac hki.symm
  have hf : y.comp f = x := by
    suffices (y.comp f).toRingHom = x.toRingHom from
      DFunLike.ext _ _ (fun a => congrArg (fun l : A →+* ℂ => l a) this)
    apply sp_inj
    apply (cancel_mono j).mp
    have hv' : sp y.toRingHom ≫ k = morphism v := congrArg morphism hv
    change sp (y.toRingHom.comp g) ≫ j = _
    rw [← sp_comp,Category.assoc,← hki,← Category.assoc,hv',he]
  rw [← hv]
  exact coordinate_immersion j i hi k hk C D f hf hki ha hb

omit [IsClosedImmersion i] in
theorem tangent_complex (ha : CompatibleAtlas a) (hb : CompatibleAtlas b) (v : Pt q) :
    DeRham.tangent b a (analyticMap i hi) v =
      (fderiv ℂ (mapInChart b a (analyticMap i hi) v (overMap i hi v)) (b.centre v)).restrictScalars ℝ :=
  ((analytic_transition i hi ha hb _ _ _ (b.centre_mem v) (by
    rw [b.chart_centre]; exact a.mem _)).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv

theorem tangent_injective [SmoothOfRelativeDimension n p] [SmoothOfRelativeDimension m q]
    (ha : CompatibleAtlas a) (hb : CompatibleAtlas b) (v : Pt q) :
    Function.Injective (DeRham.tangent b a (analyticMap i hi) v) := by
  rw [tangent_complex i hi ha hb]
  exact closed_immersive i hi ha hb v

end Jet.Analytification

end
end ConjectureE.GeometricCohomology
