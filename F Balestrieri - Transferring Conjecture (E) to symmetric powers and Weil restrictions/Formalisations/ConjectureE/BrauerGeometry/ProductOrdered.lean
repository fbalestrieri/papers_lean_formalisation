import ConjectureE.GeometricCohomology.PushFundamental

/-! # Pointed coordinate inclusions of an ordered product -/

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

theorem push_id (g : Fundamental t) : pushFundamental (𝟙 T) (Category.comp_id t) g = g := by
  apply Iso.ext
  apply NatTrans.ext
  funext C
  apply FintypeCat.hom_ext
  intro y
  apply Subtype.ext
  exact (action_compare _ (Category.comp_id t) g (𝟙 C.X) (by simp) y y
    (Category.comp_id y.val)).trans (Category.comp_id _)

theorem push_const (ht : t ≫ s = 𝟙 _) (x : space k ⟶ X) (h : t ≫ s ≫ x = x)
    (g : Fundamental t) : pushFundamental (s ≫ x) h g = 1 := by
  apply Iso.ext
  apply NatTrans.ext
  funext C
  apply FintypeCat.hom_ext
  intro y
  change Points C x at y
  let D : Cover T := ⟨T,𝟙 T⟩
  let z : Points D t := ⟨t,Category.comp_id _⟩
  have H (w : Points D t) : w.val ≫ s ≫ y.val = y.val := by
    have H' : w.val ≫ 𝟙 T = t := w.property
    rw [Category.comp_id] at H'
    rw [H',← Category.assoc,ht,Category.id_comp]
  apply Subtype.ext
  exact (action_compare _ h g (s ≫ y.val) (by
    change _ = 𝟙 T ≫ _
    rw [Category.id_comp,Category.assoc,y.property]) z y (H z)).trans (H _)

/-- The universal property characterising the ordered power over k. -/
structure Product (p : X ⟶ space k) (s : T ⟶ space k) (π : ι → (T ⟶ X)) : Prop where
  «over» : ∀ i, π i ≫ p = s
  universal : ∀ {V : Scheme.{0}} (q : V ⟶ space k) (a : ι → (V ⟶ X)),
    (∀ i, a i ≫ p = q) → ∃! b : V ⟶ T, b ≫ s = q ∧ ∀ i, b ≫ π i = a i

namespace Product
variable (h : Product p s π)

def lift {V : Scheme.{0}} (q : V ⟶ space k) (a : ι → (V ⟶ X))
    (ha : ∀ i, a i ≫ p = q) : V ⟶ T :=
  (h.universal q a ha).choose

theorem lift_over {V : Scheme.{0}} (q : V ⟶ space k) (a : ι → (V ⟶ X))
    (ha : ∀ i, a i ≫ p = q) : h.lift q a ha ≫ s = q :=
  (h.universal q a ha).choose_spec.1.1

theorem lift_proj {V : Scheme.{0}} (q : V ⟶ space k) (a : ι → (V ⟶ X))
    (ha : ∀ i, a i ≫ p = q) (i : ι) : h.lift q a ha ≫ π i = a i :=
  (h.universal q a ha).choose_spec.1.2 i

include h in
theorem ext {a b : V ⟶ T} (hs : a ≫ s = b ≫ s) (hπ : ∀ i, a ≫ π i = b ≫ π i) : a = b :=
  (h.universal (b ≫ s) (fun i => b ≫ π i) (fun i => by rw [Category.assoc,h.over])).unique
    ⟨hs,hπ⟩ ⟨rfl,fun _ => rfl⟩

variable [DecidableEq ι] (hx : x ≫ p = 𝟙 _) (ht : t ≫ s = 𝟙 _) (hπ : ∀ i, t ≫ π i = x)

/-- Vary just the ith coordinate through the fixed diagonal point. -/
def axis (i : ι) : X ⟶ T := h.lift p (fun j => if j = i then 𝟙 X else p ≫ x) (by
  intro j
  dsimp only
  split
  · rw [Category.id_comp]
  rw [Category.assoc,hx,Category.comp_id])

theorem axis_over (i : ι) : h.axis hx i ≫ s = p := h.lift_over ..

theorem axis_proj (i j : ι) : h.axis hx i ≫ π j = if j = i then 𝟙 X else p ≫ x :=
  h.lift_proj ..

include ht hπ in
theorem axis_point (i : ι) : x ≫ h.axis hx i = t := by
  apply h.ext
  · rw [Category.assoc,h.axis_over,hx,ht]
  intro j
  rw [Category.assoc,h.axis_proj,hπ]
  split
  · rw [Category.comp_id]
  rw [← Category.assoc,hx,Category.id_comp]

include ht hπ in
theorem axis_push (i j : ι) (g : Fundamental x) :
    pushFundamental (π j) (hπ j) (pushFundamental (h.axis hx i) (h.axis_point hx ht hπ i) g) =
      if j = i then g else 1 := by
  split
  · rename_i he
    rw [push_paste _ _ _ _ _ (Category.comp_id x) (by rw [h.axis_proj,if_pos he]),push_id]
  rename_i he
  have H : x ≫ p ≫ x = x := by rw [← Category.assoc,hx,Category.id_comp]
  rw [push_paste _ _ _ _ _ H (by rw [h.axis_proj,if_neg he]),push_const hx]

end Product

end
end ConjectureE.BrauerGeometry.Ordered
