import Transfer.WeilKummerDescent
import ConjectureE.SheafLift.BoundaryIncrease

/-! # Detecting a constant Brauer class by a coordinate section

A coordinate section may be defined only over a finite extension E.
When its conjugates agree on geometric Kummer pullbacks, one can trace
the boundary of a line bundle at the enlarged level n[E:k]. This avoids
division in the Brauer group and does not require a rational point over k.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Weil.Kummer
open SheafLift SheafLift.Third SheafLift.RootTrace Infinitesimal Brauer
open ConjectureE.Weil
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

attribute [local instance] ConjectureE.Weil.projection_lfp

variable {k E l : Type} [Field k] [NumberField k] [Field E] [Algebra k E] [Module.Finite k E]
    [Field l] [CharZero l] {X Y : Scheme.{0}} (p : X ⟶ space k) (q : Y ⟶ space l)
    {n : ℕ}

local notation "F" => AlgebraicClosure k
local notation "G" => multiplicativeGroup

private theorem scale_boundary [Epi (n • 𝟙 (G X))] (d : ℕ) (u : Pic.H X) :
    d • Pic.boundary n u = Pic.boundary n (d • u) :=
  (map_nsmul ((Pic.power_exact (X := X) n).extClass.postcomp (integers X)
    (show 1+1=2 from rfl)) d u).symm

include q in
/-- An arithmetic boundary on Y whose geometric restriction along every
conjugate of j is independent of the conjugate gives a constant Brauer
class on X. The coefficient level can be enlarged on Y before restriction. -/
theorem constant_by_axis (hp : Variety p) (hz : ∀ m : ℕ, 0 < m → FirstZero p m)
    (j : scalarExtension E p ⟶ Y)
    (same : ∀ m : ℕ, 0 < m → ∀ (a b : E →ₐ[k] F) (z : H Y m 2),
      rootsPullback (scalarMap p a ≫ j) m 2 z = rootsPullback (scalarMap p b ≫ j) m 2 z)
    (hn : 0 < n) (u : H Y n 2) (hu : kummerBrauer Y n hn u = 0)
    (v : H X n 2) (a : E →ₐ[k] F)
    (hv : rootsPullback (scalarMap p a ≫ j) n 2 u = geomRestriction p n v) :
    modConstants p (kummerBrauer X n hn v) = 0 := by
  letI : NumberField E := NumberField.of_module_finite k E
  letI := Fintype.ofFinite (E →ₐ[k] F)
  let d := Fintype.card (E →ₐ[k] F)
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨a⟩
  have hm := Nat.mul_pos hn hd
  haveI := power_epi q hn
  haveI := power_epi q hm
  haveI := power_epi (geometricStructure p) hn
  haveI := power_epi (geometricStructure p) hm
  obtain ⟨t,ht⟩ := Pic.of_kernel u (congrArg Subtype.val hu)
  let w := Pic.boundary (n*d) t
  let y := rootsPullback j (n*d) 2 w
  let z := tr (extensionProjection E p) (n*d) 2 y
  have hw : kummerBrauer Y (n*d) hm w = 0 := LowDegree.boundary_brauer hm t
  have hy : kummerMap _ _ 2 y = 0 := by
    have H : kummerBrauer _ (n*d) hm y = 0 := by
      unfold y
      rw [← kummerBrauer_natural,hw,map_zero]
    exact congrArg Subtype.val H
  have hzero : kummerBrauer X (n*d) hm z = 0 := by
    apply Subtype.ext
    change kummerMap _ _ 2 (tr _ _ _ y) = 0
    rw [tr_kummer,hy,map_zero]
  have hg : geomRestriction p (n*d) z =
      geomRestriction p (n*d) (increase (dvd_mul_right n d) v) := by
    change rootsPullback (extensionProjection F p) _ 2 _ =
      rootsPullback (extensionProjection F p) _ 2 _
    have ha (b : E →ₐ[k] F) :
        rootsPullback (pointAt p b) (n*d) 2 y = rootsPullback (scalarMap p a ≫ j) (n*d) 2 w := by
      change rootsPullback (scalarMap p b) _ 2 (rootsPullback j _ 2 w) = _
      rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,same _ hm b a]
    rw [ConjectureE.Weil.split_transfer,increase_pull]
    change _ = increase _ (geomRestriction p n v)
    rw [← hv,← ht,Pic.boundary_natural,LowDegree.increase_boundary,← scale_boundary]
    simp only [ha,Finset.sum_const,Finset.card_univ,w,Pic.boundary_natural,d]
  have h := modulo_eq p hp hm (hz _ hm) _ _ hg
  rw [hzero,map_zero,increase_brauer _ hn hm] at h
  exact h.symm

end
end ConjectureE.Transfer.Weil.Kummer
