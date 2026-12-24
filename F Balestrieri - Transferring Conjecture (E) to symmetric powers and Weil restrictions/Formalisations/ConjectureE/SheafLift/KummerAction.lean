import ConjectureE.SheafLift.RootLabels
import ConjectureE.SheafLift.GlobalRepresentability

/-! # The finite étale cyclic torsor attached to a Kummer class -/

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

namespace Cyclic
variable {k : Type} [Field k] {X : Scheme.{0}} {U V : X.Etale}
  {n : ℕ} [NeZero n] (p : X ⟶ space k) {ζ : k} (h : IsPrimitiveRoot ζ n)
  {z : global (nextObj (rootsOfUnity X n))} (M : LiftModel z (Brauer.topTest X))

def translate (g : Label n) : M.T ⟶ M.T :=
  (M.universal M.l (M.x + atTest (Injective.ι _) _ (shift p h g M.T))
    (by rw [map_add,M.eq,proj_zero,add_zero])).exists.choose

theorem translate_x (g : Label n) :
    res _ (translate p h M g) M.x = M.x + atTest (Injective.ι _) _ (shift p h g M.T) :=
  (M.universal M.l _ (by rw [map_add,M.eq,proj_zero,add_zero])).exists.choose_spec.2

theorem translate_res (g : Label n) (a : V ⟶ M.T) :
    res _ (a ≫ translate p h M g) M.x =
      res _ a M.x + atTest (Injective.ι _) _ (shift p h g V) := by
  rw [← res_comp,translate_x,map_add,← natural,shift_res]

theorem translate_free (e : Nonempty V.left) (a : V ⟶ M.T) (g l : Label n)
    (eq : a ≫ translate p h M g = a ≫ translate p h M l) : g = l := by
  have H := congrArg (fun m => res _ m M.x) eq
  dsimp only at H
  rw [translate_res,translate_res] at H
  exact shift_injective p h V (atTest_injective (Injective.ι _) V (add_left_cancel H))

theorem translate_trans [Smooth p] (a b : V ⟶ M.T) (v : V.left) :
    ∃ (W : X.Etale) (j : W ⟶ V) (w : W.left), j.left w = v ∧
      ∃ g, j ≫ a ≫ translate p h M g = j ≫ b := by
  obtain ⟨d,hd⟩ := exact_at _ _ (res _ b M.x - res _ a M.x)
    (by rw [map_sub,natural,natural,M.eq,onTest_res,onTest_res,sub_self])
  obtain ⟨W,j,w,hw,g,hg⟩ := local_shift p h V d v
  refine ⟨W,j,w,hw,g,M.hom_ext ((Brauer.terminalTest _).hom_ext _ _) ?_⟩
  rw [← Category.assoc,translate_res,← hg,natural,hd,map_sub,res_comp,res_comp,add_sub_cancel]

theorem translations [Smooth p] : Torsor M.l (translate p h M) := by
  refine ⟨M.surjective,?_,?_,fun _ => (Brauer.terminalTest _).hom_ext _ _,
    fun _ e => translate_free p h M e,fun _ a b _ => translate_trans p h M a b⟩
  · apply M.hom_ext ((Brauer.terminalTest _).hom_ext _ _)
    rw [translate_x,shift_one,map_zero,add_zero,res_id]
  · intro g l
    apply M.hom_ext ((Brauer.terminalTest _).hom_ext _ _)
    rw [translate_res,translate_x,translate_x,shift_mul,map_add,add_assoc]

include h in
theorem split_lifts [NumberField k] [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (fin : FiniteOverExtensions p) (prime : Nat.Prime n)
    (z : global (nextObj (rootsOfUnity X n))) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] :
    ∃ (T : X.Etale) (y : Sec (mid (rootsOfUnity X n)) T),
      atTest (proj _) _ y = onTest z T ∧
        ∃ a : scalarExtension Ω p ⟶ T.left, a ≫ T.hom = extensionProjection Ω p := by
  obtain ⟨N⟩ := LocalModels.global_model z (KummerChart.around z p prime.pos)
  have he : N.l = toTop N.T := (Brauer.terminalTest _).hom_ext _ _
  haveI : IsFinite N.T.hom := by
    have H := N.finite
    rw [he] at H
    exact H
  exact ⟨N.T,N.x,N.eq,geometric_section p fin prime (translations p h N)⟩

end Cyclic

end
end ConjectureE.SheafLift
