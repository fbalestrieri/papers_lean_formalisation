import ConjectureE.BrauerGeometry.ProductSheets
import ConjectureE.SheafLift.KummerBaseChange

/-! # Evaluating a finite flat incidence trace on the ordered configuration -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Symmetric
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Infinitesimal SheafLift SheafLift.RootTrace
variable {k L : Type} [Field k] [Field L] {X V U T Y Z S : Scheme.{0}} {n m : ℕ}

open Adelic
namespace Ordered
variable {p : X ⟶ space k} {s : V ⟶ space k} {w : Y ⟶ space k}
    (D : Ordered p s (Fin m)) (E : FlatDiagram w p) (o : V ⟶ Y)

def Transfer : Prop := ∀ (n : ℕ) (hn : 0 < n) (b : H X n 2), ∃ a : H Y n 2,
    kummerBrauer Y n hn a = E.trace (kummerBrauer X n hn b) ∧
      rootsPullback (D.q ≫ o) n 2 a = ∑ i, rootsPullback (D.j ≫ D.π i) n 2 b

theorem transfer (h : ∀ x : V, E.left.finrank (o x) = m)
    (he : Etale (pullback.snd E.left o)) (u : Fin m → (D.U ⟶ E.source))
    (hu : ∀ i, u i ≫ E.left = D.q ≫ o) (hv : ∀ i, u i ≫ E.right = D.j ≫ D.π i) :
    D.Transfer E o := by
  intro n hn b
  let c := rootsPullback E.right n 2 b
  refine ⟨tr E.left n 2 c,?_,?_⟩
  · rw [FlatDiagram.trace,AddMonoidHom.comp_apply,kummerBrauer_natural]
    apply Subtype.ext
    exact tr_kummer E.left c
  let t := pullback.snd E.left o
  let l := pullback.fst E.left o
  let f := pullback.snd t D.q
  let g := pullback.fst t D.q ≫ l
  have H : IsPullback g f E.left (D.q ≫ o) :=
    (IsPullback.of_hasPullback t D.q).paste_horiz (IsPullback.of_hasPullback E.left o)
  let a i := H.lift (u i) (𝟙 _) (by rw [hu,Category.id_comp])
  have ha (i) : a i ≫ f = 𝟙 _ := H.lift_snd ..
  have hg (i) : a i ≫ g = u i := H.lift_fst ..
  have hr (x : D.U) : f.finrank x = m :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ H x).trans (h (D.q x))
  have hi {L : Type} [Field L] (y : space L ⟶ D.U) : Function.Injective fun i => y ≫ a i := by
    intro i j e
    have hh := congrArg (· ≫ g ≫ E.right) e
    change (y ≫ a i) ≫ g ≫ E.right = (y ≫ a j) ≫ g ≫ E.right at hh
    have e' (t) : a t ≫ g ≫ E.right = D.j ≫ D.π t := by rw [← Category.assoc,hg,hv]
    rw [Category.assoc y,Category.assoc y,e',e'] at hh
    exact D.injective y hh
  rw [RootTrace.base_change H,Sheets.trace f a ha hr hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,hg]
  unfold c
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,hv]

end Ordered

end
end ConjectureE.Symmetric
