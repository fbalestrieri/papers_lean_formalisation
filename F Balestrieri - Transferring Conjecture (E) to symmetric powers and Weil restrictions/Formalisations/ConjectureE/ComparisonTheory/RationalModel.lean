import ConjectureE.ComparisonTheory.DominantModel
import ConjectureE.ComparisonTheory.PointedChange

/-! # A model of the entire relative coordinate over a base of finite type over the rationals -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.ComparisonTheory.Curves
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}}
    {A R C : Type} [CommRing A] [CommRing R] [CommRing C] {k : Type} [Field k]
open TopologicalSpace

open Spread
variable {Ω : Type} [Field Ω] {E P M N H F G : Scheme.{0}}

theorem model_over_stage {s : space Ω ⟶ space ℚ} (F : Stage s)
    [IsAffine T] [IsAffine X] {p : B ⟶ space Ω} {r : T ⟶ F.base}
    [LocallyOfFiniteType r] {i : B ⟶ T} (hi : IsPullback i p r F.pt)
    {a : S ⟶ B} {v : S ⟶ space (Polynomial Ω)} (ha : IsPullback a v p (line Ω))
    (t : X ⟶ S) [LocallyOfFiniteType t] : Nonempty (Model a t) := by
  let q := r ≫ F.down
  let b := pullback.fst q (line ℚ)
  let c := pullback.snd q (line ℚ)
  have hc : IsPullback b c q (line ℚ) := .of_hasPullback ..
  haveI : IsAffine (pullback q (line ℚ)) := .of_isPullback hc
  haveI := line_ft hc
  have he : i ≫ q = p ≫ s := by
    change i ≫ r ≫ F.down = _
    rw [← Category.assoc,hi.w,Category.assoc,F.eq]
  obtain ⟨j,hj⟩ := line_restrict ha hc he
  have H := hj.paste_vert hi
  obtain ⟨G,Y,hY,l,w,hw,hl⟩ := affine_model H t
  let d := pullback.fst (b ≫ r) G.down
  let e := pullback.fst r G.down
  have ht := IsPullback.of_hasPullback r G.down
  haveI : IsAffine (pullback r G.down) := .of_isPullback ht
  obtain ⟨m,hm,hm'⟩ := upper_square ht (IsPullback.of_hasPullback (b ≫ r) G.down)
  have hh : IsPullback (liftPoint H G) a m (liftPoint hi G) := by
    have hh' : IsPullback (liftPoint H G ≫ d) a b (liftPoint hi G ≫ e) := by
      rw [liftPoint_fst,liftPoint_fst]; exact hj
    apply hh'.of_right _ hm
    apply ht.hom_ext
    · rw [Category.assoc,← hm.w,← Category.assoc,liftPoint_fst,Category.assoc,
        liftPoint_fst,hj.w]
    · rw [Category.assoc,hm',liftPoint_snd,Category.assoc,Category.assoc,liftPoint_snd]
  exact ⟨{ T := pullback r G.down, p := e ≫ q, D := pullback (b ≫ r) G.down,
           b := m, v := d ≫ c, cart := hm.flip.paste_vert hc,
           Y := Y, r := w, i := liftPoint hi G, j := liftPoint H G, l := l,
           base := hh, total := hl }⟩

theorem rational_model [CharZero Ω] [IsAffine X] [IsAffine B] [IsIntegral B]
    {p : B ⟶ space Ω} [LocallyOfFiniteType p] {a : S ⟶ B} {v : S ⟶ space (Polynomial Ω)}
    (ha : IsPullback a v p (line Ω)) (t : X ⟶ S) [LocallyOfFiniteType t] :
    ∃ M : Model a t, IsIntegral M.T ∧ IsDominant M.i := by
  let s := spec (algebraMap ℚ Ω)
  obtain ⟨F,T,_,i,r,_,_,hi,-⟩ := relative_affine s (𝟙 _) p (p ≫ s) (by simp)
  obtain ⟨M⟩ := model_over_stage F hi ha t
  exact M.dominant

end
end ConjectureE.ComparisonTheory.Curves
