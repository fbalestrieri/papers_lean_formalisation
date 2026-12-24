import ConjectureE.ComparisonTheory.TransferTrace

/-! # Splitting formula in all degrees for a finite trace -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

universe u v w
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace System

variable {A : System.{u} X} {B : System.{v} Y} {C : System.{w} Z} {π : X → Y}

namespace Trace

variable [T2Space X] (h : FiniteMap π) (F : Trace π A B)
    {ι : Type} [Fintype ι] {g : Z → Y} {f : ι → Z → X}
    (G : Hom B C g) (E : ∀ i, Hom A C (f i)) (hg : Continuous g) (hf : ∀ i, Continuous (f i))

theorem split_shift (e : ∀ i z, π (f i z) = g z)
    (H : ∀ s, G.raw (F.raw s) = ∑ i, (E i).raw s) (s : A.shift.Raw) :
    (G.shift hg).raw ((shift h F).raw s) = ∑ i, ((E i).shift (hf i)).raw s := by
  funext z
  let t := h.representatives (g z) s
  change C.residue z (G.raw (F.raw t)) = _
  rw [H,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ((E i).shift (hf i)).app z (s (f i z))
  rw [← h.representatives_apply (g z) s _ (e i z)]
  rfl

theorem split_iter (e : ∀ i z, π (f i z) = g z)
    (H : ∀ s, G.raw (F.raw s) = ∑ i, (E i).raw s)
    (n : ℕ) (s : (A.iter n).Raw) :
    (G.iter hg n).raw ((iter h F n).raw s) = ∑ i, ((E i).iter (hf i) n).raw s := by
  induction n with
  | zero => exact H s
  | succ n ih =>
    exact split_shift h (iter h F n) (G.iter hg n) (fun i => (E i).iter (hf i) n)
      hg hf e ih s

theorem split_map (e : ∀ i z, π (f i z) = g z)
    (H : ∀ s, G.raw (F.raw s) = ∑ i, (E i).raw s) (n : ℕ) (s : A.H n) :
    G.map hg n (map h F n s) = ∑ i, (E i).map (hf i) n s := by
  obtain ⟨u,rfl⟩ := A.cls_surj n s
  simp only [map_cls,Hom.map_cls,← map_sum]
  apply congrArg ((C.cls n))
  apply (C.iter n).sections.subtype_injective
  rw [map_sum]
  exact split_iter h F G E hg hf e H n u.val

end Trace

end System

end Godement
end
end ConjectureE.GeometricCohomology
