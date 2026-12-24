import ConjectureE.BrauerGeometry.ProductOrdered
import ConjectureE.BrauerGeometry.ProductDiagonal

/-! # Disjoint coordinate endomorphisms act multiplicatively -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal EtaleScheme SheafLift
variable {k ι : Type} [Field k] {X V T U Y Z : Scheme.{0}}
    {p : X ⟶ space k} {s : T ⟶ space k} {π : ι → (T ⟶ X)}
    {t : space k ⟶ T} {x : space k ⟶ X}

open GeometricCohomology.Jet.Analytification GeometricCohomology.Jet.Analytification.Comparison
open ComplexPoints AuxiliaryTopology Hypersurface

namespace Product
variable (h : Product p s π)
    (ht : t ≫ s = 𝟙 _) (hπ : ∀ i, t ≫ π i = x)

include h ht hπ in
/-- A morphism built from two endomorphisms with disjoint sets of
varying coordinates acts by their product on the pointed group. -/
theorem separate [Smooth s] [IsAlgClosed k] (e : k →+* ℂ)
    (a b c : T ⟶ T) (ha : a ≫ s = s) (hb : b ≫ s = s) (hc : c ≫ s = s)
    (ht₁ : t ≫ a = t) (ht₂ : t ≫ b = t) (ht₃ : t ≫ c = t)
    (H : ∀ j, (b ≫ π j = a ≫ π j ∧ c ≫ π j = s ≫ x) ∨
      (c ≫ π j = a ≫ π j ∧ b ≫ π j = s ≫ x))
    (g : Fundamental t) :
    pushFundamental a ht₁ g = pushFundamental b ht₂ g * pushFundamental c ht₃ g := by
  classical
  let i := pullback.fst s (spec e)
  let q := pullback.snd s (spec e)
  have d : IsPullback i q s (spec e) := IsPullback.of_hasPullback _ _
  haveI : Smooth q := inferInstanceAs (Smooth (pullback.snd s (spec e)))
  obtain ⟨z,he⟩ := complex_point e ht
  let useLeft (j : ι) := b ≫ π j = a ≫ π j ∧ c ≫ π j = s ≫ x
  let r (j : ι) := if useLeft j then pullback.fst q q else pullback.snd q q
  let u := productMap q q ≫ spec e
  have hr (j : ι) : r j ≫ i ≫ a ≫ π j ≫ p = u := by
    rw [h.over,ha,d.w,← Category.assoc]
    have hrq : r j ≫ q = productMap q q := by
      unfold r
      split
      · rfl
      exact pullback.condition.symm
    rw [hrq]
  let m := h.lift u (fun j => r j ≫ i ≫ a ≫ π j) (fun j => by
    rw [Category.assoc,Category.assoc,Category.assoc]
    exact hr j)
  have hm : m ≫ s = u := h.lift_over ..
  have hp (j : ι) : m ≫ π j = r j ≫ i ≫ a ≫ π j := h.lift_proj ..
  obtain ⟨β,hβ⟩ := pair_map e d m hm
  have hv (v : Pt q) : morphism v ≫ i ≫ s = spec e := by
    rw [d.w,← Category.assoc,pt_over]
    exact (congrArg (· ≫ spec e) sp_id).trans (Category.id_comp _)
  have hw (v w : Pt q) (j : ι) :
      morphism (β (v,w)) ≫ i ≫ π j =
      (if useLeft j then morphism v else morphism w) ≫ i ≫ a ≫ π j := by
    rw [← Category.assoc,hβ,Category.assoc,hp,← Category.assoc]
    unfold r
    split
    · rw [product_fst]
    rw [product_snd]
  have hz (v : Pt q) (j : ι) :
      morphism z ≫ i ≫ a ≫ π j = morphism v ≫ i ≫ s ≫ x := by
    rw [← Category.assoc,← he,Category.assoc,← Category.assoc t,ht₁,hπ,
      ← Category.assoc _ s,← Category.assoc,hv]
  apply diagonal_compare e d he a b c ha hb hc ht₁ ht₂ ht₃ β _ _ _ g
  · intro v
    apply h.ext
    · rw [Category.assoc,hv,Category.assoc,Category.assoc,ha,hv]
    intro j
    rw [Category.assoc,hw,ite_self,Category.assoc,Category.assoc]
  · intro v
    apply h.ext
    · rw [Category.assoc,hv,Category.assoc,Category.assoc,hb,hv]
    intro j
    rw [Category.assoc,hw,Category.assoc,Category.assoc]
    by_cases hL : useLeft j
    · rw [if_pos hL,hL.1]
    rw [if_neg hL,((H j).resolve_left hL).2,hz]
  · intro v
    apply h.ext
    · rw [Category.assoc,hv,Category.assoc,Category.assoc,hc,hv]
    intro j
    rw [Category.assoc,hw,Category.assoc,Category.assoc]
    by_cases hL : useLeft j
    · rw [if_pos hL,hL.2,hz]
    rw [if_neg hL,((H j).resolve_left hL).1]

end Product

end
end ConjectureE.BrauerGeometry.Ordered
