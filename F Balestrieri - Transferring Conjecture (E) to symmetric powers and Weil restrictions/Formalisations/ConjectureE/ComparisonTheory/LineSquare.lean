import ConjectureE.ComparisonTheory.OpenLine

/-! # Base change of the relative affine line and complementary subschemes -/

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

variable {K : Type} [Field K]
attribute [local instance] Polynomial.algebra

theorem line_square (s : space K ⟶ space k) :
    ∃ V : space (Polynomial K) ⟶ space (Polynomial k),
      IsPullback (line K) V s (line k) := by
  let φ := (Spec.preimage s).hom
  letI : Algebra k K := φ.toAlgebra
  have he : spec (algebraMap k K) = s := Spec.map_preimage s
  refine ⟨spec (algebraMap (Polynomial k) (Polynomial K)),?_⟩
  rw [← he]
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k K (Polynomial k) (Polynomial K))

theorem line_change {p : B ⟶ space k} {a : S ⟶ B} {v : S ⟶ space (Polynomial k)}
    (H : IsPullback a v p (line k)) {i : T ⟶ B} {u : D ⟶ S} {b : D ⟶ T}
    (h : IsPullback u b a i) {q : T ⟶ space K} {s : space K ⟶ space k}
    (he : i ≫ p = q ≫ s) :
    ∃ π : D ⟶ space (Polynomial K), IsPullback b π q (line K) := by
  obtain ⟨V,hV⟩ := line_square s
  have hh := h.flip.paste_vert H
  rw [he] at hh
  have hw : (b ≫ q) ≫ s = (u ≫ v) ≫ line k := by rw [Category.assoc]; exact hh.w
  let π := hV.lift (b ≫ q) (u ≫ v) hw
  have hπ : π ≫ V = u ≫ v := hV.lift_snd ..
  rw [← hπ] at hh
  exact ⟨π,hh.of_bot (hV.lift_fst ..).symm hV⟩

theorem range_change {i : T ⟶ B} {u : D ⟶ X} {b : D ⟶ T} {a : X ⟶ B}
    (h : IsPullback u b a i) : Set.range b = i ⁻¹' Set.range a := by
  ext t
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨u d,congrArg (fun l : D ⟶ B => l d) h.w⟩
  · rintro ⟨x,hx⟩
    obtain ⟨d,_,hd⟩ := Scheme.exists_preimage_of_isPullback h x t hx
    exact ⟨d,hd⟩

theorem upper_square {i : T ⟶ B} {u : D ⟶ S} {b : D ⟶ T} {a : S ⟶ B}
    (h : IsPullback u b a i)
    {w : X ⟶ S} {l : Y ⟶ X} {g : Y ⟶ T}
    (H : IsPullback l g (w ≫ a) i) :
    ∃ m : Y ⟶ D, IsPullback l m w u ∧ m ≫ b = g := by
  have he : (l ≫ w) ≫ a = g ≫ i := by rw [Category.assoc];exact H.w
  let m := h.lift (l ≫ w) g he
  have hm : m ≫ b = g := h.lift_snd ..
  rw [← hm] at H
  exact ⟨m,H.of_bot (h.lift_fst ..).symm h,hm⟩

end
end ConjectureE.ComparisonTheory.Curves
