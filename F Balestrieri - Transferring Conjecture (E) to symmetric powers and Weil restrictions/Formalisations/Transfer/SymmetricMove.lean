import Transfer.SymmetricComparison
import Transfer.BirationalMove

/-! Transport finitely many local pairing tests through an arbitrary
common open. No finiteness hypothesis on the Brauer group of Y is needed. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
open ConjectureEGeometry.WeilEvaluation
namespace ConjectureE.Transfer.Symmetric
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels SheafLift
open Infinitesimal BrauerGeometry.Trace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  {X Y S T : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k}

namespace Bridge
variable [IsProper p] [IsProper q] (C : Bridge p q)

/-- Approximate the given tuple on Y by points on the prescribed open.
For these points viewed on X, all selected primary pairings vanish. -/
theorem move_tests (hp : Variety p) (hq : Variety q) (van : FirstZeros p)
    {P : Finset ℕ} (t : Points q) (ht : PrimaryOrthogonal q P t)
    {A : Set (Br X)} (hA : A.Finite) (hP : ∀ a ∈ A, Primary P a) (n : ℕ+) :
    ∃ (y : Points q) (u : ∀ v : Place k, space v.FieldAt ⟶ C.obj) (w : Points p),
      (∀ v, (y v).val ≫ ZeroCycle.projection v.FieldAt q = u v ≫ C.right) ∧
      (∀ v, (w v).val ≫ ZeroCycle.projection v.FieldAt p = u v ≫ C.left) ∧
      (∀ v, ModN.mkQ n.val (RationalPoint.cls _ (y v)) =
        ModN.mkQ n.val (RationalPoint.cls _ (t v))) ∧
      ∀ a ∈ A, completedBrauerManin p (residues (targets p w)) a = 0 := by
  obtain ⟨N,hn,hN⟩ := common_modulus A hA n
  choose y u hu hy using Birational.move_open hq C.right t N
  have he (v : Place k) : (u v ≫ C.left) ≫ p = 𝟙 _ ≫ toBase k v.FieldAt := by
    rw [Category.assoc, ← C.comm, ← Category.assoc, ← hu, Category.assoc]
    change _ ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.condition, ← Category.assoc, (y v).property]
  let w : Points p := fun v => ⟨pullback.lift _ _ (he v), pullback.lift_snd ..⟩
  have hw (v : Place k) : (w v).val ≫ ZeroCycle.projection v.FieldAt p = u v ≫ C.left :=
    pullback.lift_fst ..
  refine ⟨y, u, w, hu, hw,
    fun v => congrArg (reduceMap (PNat.dvd_iff.mp hn) (AddMonoidHom.id _)) (hy v), ?_⟩
  intro b hb
  let c := C.compare hp hq van b
  have hc : Primary P c := by
    obtain ⟨r, hr⟩ := hP b hb
    exact ⟨r, by unfold c; rw [← map_nsmul, hr, map_zero]⟩
  have hz : N.val • c = 0 := by unfold c; rw [← map_nsmul, hN b hb, map_zero]
  refine Eq.trans ?_ ((Birational.pairing_congr y t c N hz hy).trans (ht c hc))
  change (∑ᶠ v, invariant p local_line (canonical k) v (targets p w v) b) =
    ∑ᶠ v, invariant q local_line (canonical k) v (targets q y v) c
  apply finsum_congr
  intro v
  apply congrArg (canonical k v)
  change localEval p v (local_line v) (targets p w v) b =
    localEval q v (local_line v) (targets q y v) c
  unfold c
  rw [localEval_target, localEval_target, hw, hu, brauerPullback_comp, brauerPullback_comp,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, restrict_compare]

end Bridge

end
end ConjectureE.Transfer.Symmetric
