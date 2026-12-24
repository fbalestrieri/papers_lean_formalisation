import ConjectureE.SymmetricModels.Ordered

/-! # Base change of the ordered configuration and its torsor -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]

namespace Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : X ⟶ space k} {s : V ⟶ space k}
    (D : Ordered p s ι)
    {r : space K ⟶ space k} {a : Y ⟶ X} {p' : Y ⟶ space K}
    {c : T ⟶ V} {s' : T ⟶ space K} (A : IsPullback a p' p r) (C : IsPullback c s' s r)

namespace Change
variable {D} {u : U ⟶ D.U} {v : U ⟶ space K} {w : P ⟶ D.P} {b : P ⟶ space K}
    (H : IsPullback u v (D.j ≫ D.b) r) (G : IsPullback w b D.b r)
    {π : ι → (P ⟶ Y)} (hπ : ∀ i, π i ≫ a = w ≫ D.π i)
    (hπ' : ∀ i, π i ≫ p' = b)
    {j : U ⟶ P} (sj : IsPullback u j D.j w)
    {q : U ⟶ T} (sq : IsPullback u q D.q c)

include G A hπ hπ' in
theorem product : BrauerGeometry.Ordered.Product p' b π where
  «over» := hπ'
  universal t f hf := by
    let x := D.product.lift (t ≫ r) (fun i => f i ≫ a)
      (fun i => by rw [Category.assoc,A.w,← Category.assoc,hf])
    let l := G.lift x t (D.product.lift_over ..)
    have hl : l ≫ w = x := G.lift_fst ..
    have hl' : l ≫ b = t := G.lift_snd ..
    refine ⟨l,⟨hl',fun i => A.hom_ext ?_ ?_⟩,fun y hy => G.hom_ext ?_ ?_⟩
    · rw [Category.assoc,hπ,← Category.assoc,hl,D.product.lift_proj]
    · rw [Category.assoc,hπ',hl',hf]
    · rw [hl]
      apply D.product.ext
      · rw [Category.assoc,G.w,← Category.assoc,hy.1,D.product.lift_over]
      intro i
      rw [Category.assoc,← hπ,← Category.assoc,hy.2,D.product.lift_proj]
    exact hy.1.trans hl'.symm

include A sj hπ hπ' in
theorem distinct [IsOpenImmersion j] : BrauerGeometry.Ordered.Distinct j π := by
  intro L _ x
  have he : Set.range x ⊆ Set.range j ↔ Set.range (x ≫ w) ⊆ Set.range D.j := by
    constructor
    · rintro h _ ⟨z,rfl⟩
      obtain ⟨t,ht⟩ := h ⟨z,rfl⟩
      refine ⟨u t,?_⟩
      change (u ≫ D.j) t = w (x z)
      rw [sj.w,Scheme.Hom.comp_apply,ht]
    rintro h _ ⟨z,rfl⟩
    obtain ⟨t,ht⟩ := h ⟨z,rfl⟩
    obtain ⟨y,_,hy⟩ := Scheme.exists_preimage_of_isPullback sj t (x z) ht
    exact ⟨y,hy⟩
  rw [he,D.distinct]
  constructor
  · intro h i l e
    apply h
    dsimp only at e
    change (x ≫ w) ≫ D.π i = (x ≫ w) ≫ D.π l
    rw [Category.assoc,Category.assoc,← hπ,← hπ,← Category.assoc,← Category.assoc,e]
  intro h i l e
  apply h
  dsimp only
  apply A.hom_ext
  · rw [Category.assoc,Category.assoc,hπ,hπ,← Category.assoc,← Category.assoc]
    exact e
  rw [Category.assoc,Category.assoc,hπ',hπ']

include A C sq sj hπ hπ' in
theorem fibre [Nonempty ι] (ho : q ≫ s' = j ≫ b) (x y : space L ⟶ U) :
    x ≫ q = y ≫ q ↔ ∃ σ : Equiv.Perm ι, ∀ i, y ≫ j ≫ π i = x ≫ j ≫ π (σ i) := by
  constructor
  · intro h
    have hu : (x ≫ u) ≫ D.q = (y ≫ u) ≫ D.q := by
      rw [Category.assoc,Category.assoc,sq.w,← Category.assoc,← Category.assoc,h]
    obtain ⟨σ,hσ⟩ := (D.fibre _ _).mp hu
    refine ⟨σ,fun i => A.hom_ext ?_ ?_⟩
    · simp only [Category.assoc,hπ,← Category.assoc j w,← sj.w]
      simpa only [Category.assoc,sj.w] using hσ i
    simpa only [Category.assoc,hπ',ho] using congrArg (· ≫ s') h.symm
  rintro ⟨σ,hσ⟩
  apply C.hom_ext
  · have h : (x ≫ u) ≫ D.q = (y ≫ u) ≫ D.q := by
      refine (D.fibre _ _).mpr ⟨σ,fun i => ?_⟩
      have e := congrArg (· ≫ a) (hσ i)
      simpa only [Category.assoc,hπ,← Category.assoc j w,← sj.w] using e
    rw [Category.assoc,Category.assoc,sq.w] at h
    rw [Category.assoc,Category.assoc,h]
  rw [Category.assoc,Category.assoc,ho]
  obtain ⟨i⟩ := ‹Nonempty ι›
  have e := congrArg (· ≫ p') (hσ i)
  simpa only [Category.assoc,hπ'] using e.symm

include H G A C in
def model [Nonempty ι] : Ordered p' s' ι := by
  let l := G.lift (u ≫ D.j) v (by rw [Category.assoc,H.w])
  let g := C.lift (u ≫ D.q) v (by rw [Category.assoc,D.over,H.w])
  have hj : l ≫ b = v := G.lift_snd ..
  have hq : g ≫ s' = v := C.lift_snd ..
  have hj' : IsPullback u l D.j w := by
    refine IsPullback.of_bot ?_ (show u ≫ D.j = l ≫ w from (G.lift_fst ..).symm) G
    rw [hj]; exact H
  have hq' : IsPullback u g D.q c := by
    refine IsPullback.of_bot ?_ (show u ≫ D.q = g ≫ c from (C.lift_fst ..).symm) C
    rw [hq,D.over]; exact H
  let e (i : ι) := A.lift (w ≫ D.π i) b (by rw [Category.assoc,D.product.over,G.w])
  have he (i) : e i ≫ a = w ≫ D.π i := A.lift_fst ..
  have hp (i) : e i ≫ p' = b := A.lift_snd ..
  haveI : IsOpenImmersion l := MorphismProperty.of_isPullback hj' D.immersion
  haveI : IsFinite g := MorphismProperty.of_isPullback hq' D.finite
  haveI : Etale g := MorphismProperty.of_isPullback hq' D.etale
  haveI : Surjective g := MorphismProperty.of_isPullback hq' D.surjective
  exact {
    P := P
    b := b
    π := e
    product := product A G he hp
    U := U
    j := l
    distinct := distinct A he hp hj'
    q := g
    «over» := hq.trans hj.symm
    fibre := fibre A C he hp hj' hq' (hq.trans hj.symm) }

variable [Nonempty ι]
include H G A C

theorem q_sq : IsPullback u (model A C H G).q D.q c := by
  refine IsPullback.of_bot ?_ (show u ≫ D.q = (model A C H G).q ≫ c from
    (C.lift_fst ..).symm) C
  rw [show (model A C H G).q ≫ s' = v from C.lift_snd ..,D.over]
  exact H

theorem j_sq : IsPullback u (model A C H G).j D.j w := by
  refine IsPullback.of_bot ?_ (show u ≫ D.j = (model A C H G).j ≫ w from
    (G.lift_fst ..).symm) G
  rw [show (model A C H G).j ≫ b = v from G.lift_snd ..]
  exact H

theorem proj (i : ι) : (model A C H G).π i ≫ a = w ≫ D.π i :=
  A.lift_fst ..

theorem action (σ : Equiv.Perm ι) :
    (model A C H G).action σ ≫ u = u ≫ D.action σ := by
  let M := model A C H G
  have he (i) : u ≫ D.j ≫ D.π i = M.j ≫ M.π i ≫ a := by
    rw [← Category.assoc,(j_sq A C H G).w,Category.assoc,← proj A C H G]
  have hb : u ≫ D.j ≫ D.b = M.j ≫ M.b ≫ r := by
    rw [← Category.assoc,(j_sq A C H G).w,Category.assoc,G.w]
    rfl
  change M.action σ ≫ u = _
  apply D.ext
  · rw [Category.assoc,Category.assoc,← Category.assoc (D.action σ),D.action_j,
      Category.assoc,D.reindex_over,hb,← Category.assoc M.j,← Category.assoc,
      ← Category.assoc (M.action σ) M.j,M.action_j]
    simp only [Category.assoc]
    rw [← Category.assoc (M.reindex σ),M.reindex_over]
  intro i
  rw [Category.assoc,Category.assoc,D.action_eval,he,he]
  simpa only [Category.assoc] using congrArg (· ≫ a) (M.action_eval σ i)

end Change
end Ordered
end
end ConjectureE.Symmetric
