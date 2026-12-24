import ConjectureE.BrauerGeometry.ProductSheets
import ConjectureE.BrauerGeometry.ImageCriterion

/-! # A finite étale cover determined by ordered evaluations -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {T : Scheme.{0}} {k : Type} [Field k]
open Symmetric
namespace Tuple

variable {V U A B W : Scheme.{0}} {m : ℕ}

theorem cover_by_marks (q : U ⟶ V) [Surjective q] (p : A ⟶ V)
    [IsFinite p] [Etale p] (h : ∀ x, p.finrank x = m)
    (a : Fin m → (U ⟶ A)) (ha : ∀ i, a i ≫ p = q)
    (hi : ∀ {L : Type} [Field L] (z : space L ⟶ U), Function.Injective fun i => z ≫ a i) :
    ∀ x, ∃ i, x ∈ Set.range (a i) := by
  let f := pullback.fst p q
  let g := pullback.snd p q
  let c i := pullback.lift (a i) (𝟙 U) ((ha i).trans (Category.id_comp _).symm)
  have hc (i) : c i ≫ g = 𝟙 _ := pullback.lift_snd ..
  have hc' (i) : c i ≫ f = a i := pullback.lift_fst ..
  have hr (x : U) : g.finrank x = m :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ (IsPullback.of_hasPullback p q) x).trans (h _)
  have inj {L : Type} [Field L] (z : space L ⟶ U) : Function.Injective fun i => z ≫ c i := by
    intro i j e
    apply hi z
    dsimp only at e ⊢
    rw [← hc',← hc',← Category.assoc,e,Category.assoc]
  intro x
  obtain ⟨z,hz⟩ := f.surjective x
  let t := (pullback p q : Scheme.{0}).fromSpecResidueField z
  let y := IsLocalRing.closedPoint ((pullback p q : Scheme.{0}).residueField z)
  obtain ⟨i,he⟩ := Sheets.full g c hc hr inj t
  refine ⟨i,(t ≫ g) y,?_⟩
  have H : (t ≫ g) ≫ a i = t ≫ f := by rw [← hc',← Category.assoc,he]
  refine (congrArg (fun l => l y) H).trans ?_
  rw [Scheme.Hom.comp_apply,show t y = z from Scheme.fromSpecResidueField_apply _ _,hz]

theorem same_marked_image (q : U ⟶ V) [Surjective q] (p : A ⟶ V) (r : B ⟶ V)
    [IsFinite p] [Etale p] [IsFinite r] [Etale r] (hp : ∀ x, p.finrank x = m)
    (hr : ∀ x, r.finrank x = m) (a : Fin m → (U ⟶ A)) (b : Fin m → (U ⟶ B))
    (ha : ∀ i, a i ≫ p = q) (hb : ∀ i, b i ≫ r = q)
    (f : A ⟶ T) (g : B ⟶ T) (he : ∀ i, a i ≫ f = b i ≫ g)
    (hi : ∀ {L : Type} [Field L] (z : space L ⟶ U),
      Function.Injective fun i => z ≫ a i ≫ f) :
    Set.range f = Set.range g := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨i,y,rfl⟩ := cover_by_marks q p hp a ha
      (fun z i j h => hi z (by dsimp only at h ⊢; rw [← Category.assoc,h,Category.assoc])) x
    exact ⟨b i y,congrArg (fun l => l y) (he i).symm⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,y,rfl⟩ := cover_by_marks q r hr b hb
    (fun z i j h => hi z (by dsimp only at h ⊢; rw [he,he,← Category.assoc,h,Category.assoc])) x
  exact ⟨a i y,congrArg (fun l => l y) (he i)⟩

def Determines (p : A ⟶ V) (x : A ⟶ T) : Prop :=
  ∀ {Z : Scheme.{0}} (f g : Z ⟶ A), f ≫ p = g ≫ p → f ≫ x = g ≫ x → f = g

theorem graph_closed (s : V ⟶ space k) (t : T ⟶ space k) [IsSeparated t]
    (p : A ⟶ V) [IsFinite p] (x : A ⟶ T) (h : p ≫ s = x ≫ t)
    (hx : Determines p x) : IsClosedImmersion (pullback.lift p x h) := by
  let c := pullback.lift p x h
  haveI : IsProper (c ≫ pullback.fst s t) := by unfold c; rw [pullback.lift_fst]; infer_instance
  apply (IsClosedImmersion.iff_isProper_and_mono c).mpr
  refine ⟨IsProper.of_comp c (pullback.fst s t),⟨fun {Z} f g e => hx f g ?_ ?_⟩⟩
  · rw [← show c ≫ pullback.fst s t = p from pullback.lift_fst ..,← Category.assoc,
      ← Category.assoc,e]
  rw [← show c ≫ pullback.snd s t = x from pullback.lift_snd ..,← Category.assoc,
    ← Category.assoc,e]

theorem determines_pull (r : B ⟶ W) (z : B ⟶ T) (i : V ⟶ W)
    (h : Determines r z) :
    Determines (pullback.snd r i) (pullback.fst r i ≫ z) := by
  intro Z a b he hv
  apply pullback.hom_ext _ he
  apply h
  · rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc,he,Category.assoc]
  rw [Category.assoc,Category.assoc,hv]

/-- Two finite étale families of pairwise distinct marked points form
a Cartesian square if the ordered tuples over a common surjective cover
give the same evaluations. -/
theorem square_of_labels (q : U ⟶ V) [Surjective q] (p : A ⟶ V) (r : B ⟶ W)
    [IsFinite p] [Etale p] [IsFinite r] [Etale r] (hp : ∀ x, p.finrank x = m)
    (hr : ∀ x, r.finrank x = m) (i : V ⟶ W)
    (s : V ⟶ space k) [Smooth s] (t : T ⟶ space k) [IsSeparated t]
    (x : A ⟶ T) (z : B ⟶ T) (hx : Determines p x) (hz : Determines r z)
    (hx' : x ≫ t = p ≫ s) (hz' : pullback.fst r i ≫ z ≫ t = pullback.snd r i ≫ s)
    (a : Fin m → (U ⟶ A)) (b : Fin m → (U ⟶ B))
    (ha : ∀ l, a l ≫ p = q) (hb : ∀ l, b l ≫ r = q ≫ i)
    (he : ∀ l, a l ≫ x = b l ≫ z)
    (hi : ∀ {L : Type} [Field L] (u : space L ⟶ U),
      Function.Injective fun l => u ≫ a l ≫ x) :
    ∃ c : A ⟶ B, IsPullback c p r i ∧ c ≫ z = x := by
  let d := pullback.snd r i
  let e := pullback.fst r i
  let w := e ≫ z
  have hw : w ≫ t = d ≫ s := (Category.assoc _ _ _).trans hz'
  let u := pullback.lift p x hx'.symm
  let v := pullback.lift d w hw.symm
  haveI : IsClosedImmersion u := graph_closed s t p x _ hx
  haveI : IsClosedImmersion v := graph_closed s t d w _ (determines_pull r z i hz)
  haveI := Image.reduced_smooth (p ≫ s)
  haveI := Image.reduced_smooth (d ≫ s)
  have hd (y) : d.finrank y = m :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ (IsPullback.of_hasPullback r i) y).trans (hr _)
  let a' l := pullback.lift (b l) q (hb l)
  have he' (l) : a l ≫ u = a' l ≫ v := by
    apply pullback.hom_ext
    · simp only [u,v,a',d,Category.assoc,pullback.lift_fst,pullback.lift_snd,ha]
    simp only [u,v,a',w,e,Category.assoc,pullback.lift_snd,pullback.lift_fst_assoc,he]
  have hi' {L : Type} [Field L] (y : space L ⟶ U) :
      Function.Injective (fun l => y ≫ a l ≫ u) := by
    intro l l' h
    apply hi y
    simpa only [u,Category.assoc,pullback.lift_snd] using
      congrArg (· ≫ pullback.snd s t) h
  obtain ⟨c,hc,hc'⟩ := Image.reduced_iso (same_marked_image q p d hp hd a a' ha
    (fun _ => pullback.lift_snd ..) u v he' hi')
  have hl : c ≫ d = p := by
    simpa only [u,v,Category.assoc,pullback.lift_fst] using
      congrArg (· ≫ pullback.fst s t) hc'
  have hec : c ≫ w = x := by
    simpa only [u,v,Category.assoc,pullback.lift_snd] using
      congrArg (· ≫ pullback.snd s t) hc'
  have sq : IsPullback c p d (𝟙 V) := .of_horiz_isIso ⟨by rw [hl,Category.comp_id]⟩
  have h := sq.paste_horiz (IsPullback.of_hasPullback r i)
  rw [Category.id_comp] at h
  exact ⟨_,h,(Category.assoc _ _ _).trans hec⟩

end Tuple

end
end ConjectureE.BrauerGeometry.Trace
