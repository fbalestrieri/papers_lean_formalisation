import ConjectureE.ComparisonTheory.GodementStalks
import ConjectureE.ComparisonTheory.GodementCycles
import ConjectureE.ComparisonTheory.GodementShift

/-! # Dimension shifting singular cocycles into Godement cohomology -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

open CategoryTheory TopologicalSpace Lefschetz.Support
open Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial

namespace Co

variable {X Y Z : TopCat.{0}} {x y : X} {K L : Type} [CommRing K] [CommRing L]
    {n m : ℕ}

variable (h : LocallyContractibleSpace X) (K : Type) [CommRing K] (k : ℕ)

/-- Apply the successive connecting maps for the singular cochain sheaves. -/
def descend (j r : ℕ) (e : r+j = k) : (Zs X K j).H r →+ (Zs X K 0).H k := by
  induction j generalizing r with
  | zero =>
    have e' : r = k := e
    subst r
    exact AddMonoidHom.id _
  | succ j ih => exact (ih (r+1) (by omega)).comp ((row h K j).delta r)

theorem descend_step (j r : ℕ) (e : r+(j+1) = k) (s : (Zs X K (j+1)).H r) :
    descend h K k (j+1) r e s = descend h K k j (r+1) (by omega) ((row h K j).delta r s) := rfl

theorem descend_surj [T2Space X] [ParacompactSpace X] (j r : ℕ) (e : r+j = k) :
    Function.Surjective (descend h K k j r e) := by
  induction j generalizing r with
  | zero =>
    have e' : r = k := e
    subst r
    exact Function.surjective_id
  | succ j ih =>
    exact (ih (r+1) (by omega)).comp ((row h K j).delta_surj (fine X K j) r)

theorem descend_inj [T2Space X] [ParacompactSpace X] (j r : ℕ) (e : r+1+j = k) :
    Function.Injective (descend h K k j (r+1) e) := by
  induction j generalizing r with
  | zero =>
    have e' : r+1 = k := e
    subst k
    exact Function.injective_id
  | succ j ih =>
    intro a b he
    rw [descend_step,descend_step] at he
    exact (row h K j).delta_inj (fine X K j) r (ih (r+1) (by omega) he)

def toZeroCycles : Cycle X K k →+ (Zs X K 0).H k :=
  (descend h K k k 0 (Nat.zero_add k)).comp
    (((Zs X K k).cls 0).comp (cycleSection X K k))

theorem toZero_surj [T2Space X] [ParacompactSpace X] :
    Function.Surjective (toZeroCycles h K k) :=
  (descend_surj h K k k 0 (Nat.zero_add k)).comp
    (((Zs X K k).cls_surj 0).comp (cycle_surj k))

theorem toZero_kernel [T2Space X] [ParacompactSpace X] (c : Cycle X K k) :
    toZeroCycles h K k c = 0 ↔ cls c = 0 := by
  cases k with
  | zero =>
    change (Zs X K 0).cls 0 (cycleSection X K 0 c) = 0 ↔ _
    rw [System.cls_zero_zero]
    refine ⟨cycle_zero c,fun hc => ?_⟩
    obtain ⟨v,hv⟩ := (cls_zero c).mp hc
    have he : c = 0 := Subtype.ext (hv.symm.trans (zero_d _ v))
    rw [he,map_zero]
  | succ k =>
    rw [cycle_kernel]
    refine Eq.to_iff ?_
    let F := descend h K (k+1) k 1 (by omega)
    have hi : Function.Injective F := descend_inj h K (k+1) k 0 (by omega)
    change (F ((row h K k).delta 0 ((Zs X K (k+1)).cls 0
      (cycleSection X K (k+1) c))) = 0) = _
    rw [← map_zero F,hi.eq_iff,(row h K k).delta_exact]

end Co

end Godement

end
end ConjectureE.GeometricCohomology
