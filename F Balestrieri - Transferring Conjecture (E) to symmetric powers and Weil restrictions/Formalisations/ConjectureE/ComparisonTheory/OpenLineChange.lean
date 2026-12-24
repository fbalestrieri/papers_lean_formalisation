import ConjectureE.ComparisonTheory.LineSquare

/-! # Extending a chart across a change of base -/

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

theorem open_line_of_change {p : B ⟶ space k} {a : S ⟶ B} {v : S ⟶ space (Polynomial k)}
    (H : IsPullback a v p (line k)) {i : T ⟶ B}
    {q : T ⟶ space K} {s : space K ⟶ space k} (he : i ≫ p = q ≫ s)
    (z : Z ⟶ S) [IsClosedImmersion z] [IsFinite (pullback.snd (z ≫ a) i)]
    [Etale (pullback.snd (z ≫ a) i)] (j : U ⟶ S) [IsOpenImmersion j]
    (hj : Set.range j = (Set.range z)ᶜ) (w : X ⟶ U) [IsFinite w] [Etale w]
    {l : Y ⟶ X} {g : Y ⟶ T} (h : IsPullback l g (w ≫ j ≫ a) i) :
    Nonempty (OpenLine q g) := by
  let u := pullback.fst a i
  let b := pullback.snd a i
  obtain ⟨π,hπ⟩ := line_change H (IsPullback.of_hasPullback a i) he
  let c := pullback.snd z u
  let e := pullback.snd j u
  have hc := (IsPullback.of_hasPullback z u).paste_vert (IsPullback.of_hasPullback a i)
  have he' := (IsPullback.of_hasPullback j u).paste_vert (IsPullback.of_hasPullback a i)
  haveI : IsFinite (c ≫ b) := by
    rw [← hc.isoPullback_hom_snd]
    infer_instance
  haveI : Etale (c ≫ b) := by
    rw [← hc.isoPullback_hom_snd]
    infer_instance
  obtain ⟨m,hm,hm'⟩ := upper_square he' h
  haveI : IsFinite m := by rw [← hm.isoPullback_hom_snd]; infer_instance
  haveI : Etale m := by rw [← hm.isoPullback_hom_snd]; infer_instance
  refine ⟨{ A := pullback a i, a := b, v := π, cart := hπ,
            Z := pullback z u, z := c, U := pullback j u, j := e,
            complement := ?_, w := m, eq := hm' }⟩
  rw [range_change (IsPullback.of_hasPullback j u),range_change (IsPullback.of_hasPullback z u),hj]
  rfl

theorem OpenLine.change {p : B ⟶ space k} {f : X ⟶ B} (H : OpenLine p f)
    {i : T ⟶ B} {q : T ⟶ space K} {s : space K ⟶ space k} (he : i ≫ p = q ≫ s)
    {l : Y ⟶ X} {g : Y ⟶ T} (h : IsPullback l g f i) : Nonempty (OpenLine q g) := by
  apply open_line_of_change H.cart he H.z H.j H.complement H.w (l := l)
  rw [H.eq]
  exact h

end
end ConjectureE.ComparisonTheory.Curves
