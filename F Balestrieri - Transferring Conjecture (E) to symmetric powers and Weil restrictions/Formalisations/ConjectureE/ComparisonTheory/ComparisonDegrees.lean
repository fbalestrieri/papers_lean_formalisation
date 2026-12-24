import ConjectureE.ComparisonTheory.ComparisonEdge
import ConjectureE.ComparisonTheory.ComparisonEfface

/-! # The étale to analytic comparison in arbitrary degree -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace Comparison

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement

variable {K L M : Type} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]

variable (p : X ⟶ Spec CField)

variable [Smooth p] (K : Type) [AddCommGroup K] (k : ℕ)

open ConjectureE.ComparisonTheory

def advance : (r j : ℕ) → j+(r+1) = k →
    (Sheaf.H.{0} (cycles p K j) (r+1) →+ (coeff p K).H k)
  | 0,j,e => e ▸ edge p K j
  | r+1,j,e => (advance r (j+1) (by omega)).comp (step p K j r)

theorem advance_delta (r j : ℕ) (e : j+(r+1+1) = k)
    (s : Sheaf.H.{0} (quotient p K j) (r+1)) :
    advance p K k (r+1) j e (delta p K j (r+1) s) =
      advance p K k r (j+1) (by omega) (extPost s (includeQ p K j)) := by
  rw [advance,AddMonoidHom.comp_apply,step_delta]

theorem advance_injective (h : Effaceable p n (k-1)) (r j : ℕ) (e : j+(r+1) = k) :
    Function.Injective (advance p (ZMod n) k r j e) := by
  induction r generalizing j with
  | zero =>
    subst k
    exact edge_injective p (ZMod n) j
  | succ r ih =>
    haveI : IsIso (includeQ p (ZMod n) j) := includeQ_iso p h (by omega)
    rw [advance]
    intro x y he
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at he
    exact (step_bijective p (ZMod n) j r).injective (ih (j+1) (by omega) he)

theorem advance_surjective (h : Effaceable p n k) (r j : ℕ) (e : j+(r+1) = k) :
    Function.Surjective (advance p (ZMod n) k r j e) := by
  induction r generalizing j with
  | zero =>
    subst k
    haveI := includeQ_iso p h (k := j) le_rfl
    exact edge_surjective p (ZMod n) j
  | succ r ih =>
    haveI : IsIso (includeQ p (ZMod n) j) := includeQ_iso p h (by omega)
    rw [advance]
    intro x
    obtain ⟨s,hs⟩ := ih (j+1) (by omega) x
    obtain ⟨t,rfl⟩ := (step_bijective p (ZMod n) j r).surjective s
    exact ⟨t,hs⟩

def analytical : (k : ℕ) → (Sheaf.H.{0} (cycles p K 0) k →+ (coeff p K).H k)
  | 0 => ((coeff p K).cls 0).comp
      ((regular p K 0).toAddMonoidHom.comp Ext.addEquiv₀.toAddMonoidHom)
  | r+1 => advance p K (r+1) r 0 (Nat.zero_add _)

theorem analytical_injective (h : Effaceable p n (k-1)) :
    Function.Injective (analytical p (ZMod n) k) := by
  cases k with
  | zero =>
    have hc : Function.Injective ((coeff p (ZMod n)).cls 0) :=
      (injective_iff_map_eq_zero _).mpr fun t => (System.cls_zero_zero _ t).mp
    exact hc.comp ((regular p (ZMod n) 0).injective.comp Ext.addEquiv₀.injective)
  | succ r => exact advance_injective p _ h r 0 (Nat.zero_add _)

theorem analytical_surjective (h : Effaceable p n k) :
    Function.Surjective (analytical p (ZMod n) k) := by
  cases k with
  | zero =>
    exact ((coeff p (ZMod n)).cls_surj 0).comp
      ((regular p (ZMod n) 0).surjective.comp Ext.addEquiv₀.surjective)
  | succ r => exact advance_surjective p _ h r 0 (Nat.zero_add _)

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
