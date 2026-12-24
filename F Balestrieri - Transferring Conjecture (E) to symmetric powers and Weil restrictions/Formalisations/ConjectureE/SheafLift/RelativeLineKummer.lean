import ConjectureE.SheafLift.RelativePicard
import ConjectureE.SheafLift.PicardBoundary
import ConjectureE.SheafLift.GeometricPicard

/-! # Affine-line invariance of degree-two étale cohomology with Kummer coefficients -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

open Family
variable {X Y : Scheme.{0}} {k : Type} [Field k] [CharZero k]
    {p : Y ⟶ space k} {f : X ⟶ Y} {q : X ⟶ line k}
    {n : ℕ}

theorem roots_of_picard_brauer (f : X ⟶ Y) (hn : 0 < n)
    [Epi (n • 𝟙 (multiplicativeGroup X))] [Epi (n • 𝟙 (multiplicativeGroup Y))]
    (hp : Function.Surjective (cohomologicalPullback f 1))
    (hb : Function.Surjective (brauerPullback f)) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    Function.Surjective (rootsPullback f n 2) := by
  intro c
  obtain ⟨b,he⟩ := hb (kummerBrauer X n hn c)
  have hc : kummerBrauer Y n hn (rootsPullback s n 2 c) = b := by
    rw [← kummerBrauer_natural,← he,← AddMonoidHom.comp_apply,brauerPullback_section _ _ hs]
    rfl
  have hz : kummerMap X n 2 (c - rootsPullback f n 2 (rootsPullback s n 2 c)) = 0 := by
    have e : kummerBrauer X n hn (c - rootsPullback f n 2 (rootsPullback s n 2 c)) = 0 := by
      rw [map_sub,← kummerBrauer_natural,hc,he,sub_self]
    exact congrArg Subtype.val e
  obtain ⟨t,ht⟩ := Pic.of_kernel _ hz
  obtain ⟨u,rfl⟩ := hp t
  refine ⟨Pic.boundary n u + rootsPullback s n 2 c,?_⟩
  rw [map_add,Pic.boundary_natural,ht,sub_add_cancel]

theorem relative_line_roots [IsIntegral Y] [Smooth p]
    (sq : IsPullback q f (lineBase k) p) (hn : 0 < n) :
    Function.Surjective (rootsPullback f n 2) := by
  let s := sq.lift (p ≫ atMap (0 : k)) (𝟙 Y)
    (by rw [Category.assoc,at_base,Category.comp_id,Category.id_comp])
  haveI := power_epi p hn
  haveI := power_epi (f ≫ p) hn
  exact roots_of_picard_brauer f hn (Pic.line_picard sq) (relative_line_brauer p sq)
    s (sq.lift_snd ..)

end
end ConjectureE.SheafLift
