import ConjectureE.GeometricCohomology.ResidualAvoid
import ConjectureE.GeometricCohomology.LocalExtension

/-! # Local extension from a finite flat trace -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Purity
open SliceTest
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace Divisor
variable {k : Type} [Field k] [CharZero k]

variable {P R U W O V N : Scheme.{0}}

/-- Two open tests over an irreducible scheme meet. -/
theorem open_test [IrreducibleSpace Y] [Nonempty T] [Nonempty S] (p : T ⟶ Y)
    [UniversallyOpen p] (i : S ⟶ Y) [IsOpenImmersion i] :
    Nonempty (pullback p i : Scheme.{0}) := by
  obtain ⟨_, ⟨y, rfl⟩, x, e⟩ := (i.isOpenMap.isOpen_range.dense (Set.range_nonempty i)).inter_open_nonempty
    _ p.isOpenMap.isOpen_range (Set.range_nonempty p)
  obtain ⟨z, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := i) y x e.symm
  exact ⟨z⟩

/-- Cancel the residual trace in a Brauer comparison. -/
theorem cancel_residual {x : H O n 2} {y : H U n 2} {z : H N n 2} {r : H T n 2}
    (hn : 0 < n) (d : V ⟶ O) (q : V ⟶ T) (b : T ⟶ N)
    (e : V ⟶ S) (u : S ⟶ U) (v : S ⟶ N) (he : e ≫ v = q ≫ b)
    (hz : kummerBrauer S n hn (rootsPullback u n 2 y) =
      kummerBrauer S n hn (rootsPullback v n 2 z))
    (ht : rootsPullback (e ≫ u) n 2 y =
      rootsPullback d n 2 x + rootsPullback q n 2 r) :
    kummerBrauer V n hn (rootsPullback d n 2 x) =
      kummerBrauer V n hn (rootsPullback q n 2 (rootsPullback b n 2 z - r)) := by
  have H := congrArg (brauerPullback e) hz
  rw [kummerBrauer_natural, kummerBrauer_natural, ← AddMonoidHom.comp_apply
    (rootsPullback e n 2), ← rootsPullback_comp, ht, ← AddMonoidHom.comp_apply
    (rootsPullback e n 2), ← rootsPullback_comp, he, rootsPullback_comp,
    AddMonoidHom.comp_apply, map_add] at H
  rw [map_sub, map_sub, ← H, add_sub_cancel_right]

/-- Suppose a finite flat projection is étale on W and separates a
point of W from the rest of the closed subset. Local extension of the
trace then gives local extension of the class at this point. -/
theorem local_of_trace [IrreducibleSpace Y]
    (j : O ⟶ X) [IsOpenImmersion j] (f : X ⟶ Y)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    (a : W ⟶ X) [IsOpenImmersion a] [Etale (a ≫ f)]
    (t : W) [Mono (X.fromSpecResidueField (a t) ≫ f)]
    (hp : ∀ b : X, b ∉ Set.range j → f b = f (a t) → b = a t)
    {i : U ⟶ Y} [IsOpenImmersion i] {s : S ⟶ X} {p : S ⟶ U}
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    (sq : IsPullback s p f i) (b : S ⟶ O) (hb : b ≫ j = s)
    (hn : 0 < n) (x : H O n 2)
    (h : LocalExtension i hn (tr p n 2 (rootsPullback b n 2 x)) (f (a t))) :
    LocalExtension j hn x (a t) := by
  let w := a ≫ f
  let g := pullback.snd w f
  let k := pullback.fst w f
  let u := graph f a
  have eg : u ≫ g = a := pullback.lift_snd ..
  have ek : u ≫ k = 𝟙 W := pullback.lift_fst ..
  haveI := graph_open f a
  haveI := graph_closed f a
  obtain ⟨R, v, hv, hvc, hc, hv'⟩ := complement u
  obtain ⟨N, D, l, m, o, z, hl, hm, hD, ht, eo, hz⟩ := h
  obtain ⟨T, r, B, c, hr, hrt, hB, he⟩ :=
    avoid_near (v ≫ k) (v ≫ g) j w l t ht (avoid f a j t hp v hv')
  haveI : Nonempty T := ⟨hrt.choose⟩
  let q := pullback.fst (r ≫ w) (m ≫ i)
  let e := pullback.snd (r ≫ w) (m ≫ i)
  haveI := open_test (r ≫ w) (m ≫ i)
  have eq : e ≫ m ≫ i = q ≫ r ≫ w := pullback.condition.symm
  have eo' : e ≫ o = q ≫ B := by rw [← cancel_mono l, Category.assoc, ← eo,
    Category.assoc, hB, eq]
  have ef : ((q ≫ r) ≫ a) ≫ f = (e ≫ m) ≫ i := by
    rw [Category.assoc, Category.assoc q, Category.assoc e]
    exact eq.symm
  let d := sq.lift _ _ ef ≫ b
  have hd : d ≫ j = (q ≫ r) ≫ a := by
    rw [show d = sq.lift _ _ ef ≫ b from rfl, Category.assoc, hb, sq.lift_fst]
  haveI : IsOpenImmersion (d ≫ j) := by rw [hd]; infer_instance
  let y := tr (pullback.fst r (v ≫ k)) n 2 (rootsPullback c n 2 x)
  refine ⟨T, _, r ≫ a, d, q, rootsPullback B n 2 z - y, inferInstance,
    IsOpenImmersion.of_comp d j, inferInstance,
    ⟨hrt.choose, congrArg a hrt.choose_spec⟩, hd.trans (Category.assoc ..), ?_⟩
  apply cancel_residual hn d q B e m o eo' hz
  exact compare_trace u v sq (IsPullback.of_hasPullback w f).flip ek hc j b hb r q (e ≫ m)
    (by rw [Category.assoc, Category.assoc q]; exact eq) d (by rwa [eg]) c he x

end
end ConjectureE.SheafLift.Purity
