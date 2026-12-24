import ConjectureE.SheafLift.NoCharacters

/-! # Open-kernel abelian quotients of the geometric fundamental group -/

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
open EtaleScheme
variable {G : Type*} [CommGroup G]

theorem character_exists [Finite G] [Nontrivial G] :
    ∃ (n : ℕ) (_ : NeZero n) (χ : G →* Label n), ∃ x, χ x ≠ 1 := by
  obtain ⟨H,hH,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  obtain ⟨x,hx⟩ : ∃ x, x ∉ H := by
    by_contra! h
    exact hH.1 (top_unique fun x _ => h x)
  let q := QuotientGroup.mk' H
  let K := Subgroup.zpowers (q x)
  have he : K.comap q = ⊤ := by
    apply hH.lt_iff.mp
    refine lt_of_le_not_ge (fun y hy => ?_) (fun h => hx (h (show x ∈ K.comap q from
      Subgroup.mem_zpowers _)))
    rw [Subgroup.mem_comap,show q y = 1 from (QuotientGroup.eq_one_iff y).mpr hy]
    exact K.one_mem
  have hc : IsCyclic (G ⧸ H) := by
    apply isCyclic_iff_exists_zpowers_eq_top.mpr
    refine ⟨q x,top_unique ?_⟩
    intro y _
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective H y
    exact show z ∈ K.comap q by rw [he]; exact Subgroup.mem_top _
  let e := (zmodCyclicMulEquiv hc).symm
  have hn : NeZero (Nat.card (G ⧸ H)) := ⟨Nat.card_pos.ne'⟩
  refine ⟨_,hn,e.toMonoidHom.comp q,x,fun h => hx ((QuotientGroup.eq_one_iff x).mp ?_)⟩
  exact e.injective (h.trans (map_one e).symm)

variable {X : Scheme.{0}} {k Ω : Type} [Field k] [Field Ω] {η : space Ω ⟶ X}

theorem finite_image (p : X ⟶ space k) [Smooth p] [QuasiCompact p]
    (ρ : Fundamental η →* G) (ho : IsOpen (ρ.ker : Set (Fundamental η))) : Finite ρ.range := by
  obtain ⟨C,x,_,hx⟩ := integral_detection p ho ρ.ker.one_mem
  choose t ht using ρ.rangeRestrict_surjective
  apply Finite.of_injective (fun y => onFibre C (t y) x)
  intro a b e
  dsimp only at e
  have H := hx ((t b)⁻¹ * t a) (by
    rw [map_mul,Equiv.Perm.mul_apply,e,← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl)
  change (t b)⁻¹ * t a ∈ ρ.ker at H
  rw [← ρ.ker_rangeRestrict,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one,ht,ht] at H
  exact H.symm

end Cyclic

end
end ConjectureE.SheafLift
