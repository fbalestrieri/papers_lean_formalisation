import ConjectureE.BrauerGeometry.ProductCoordinates

/-! # Decomposing the action into individual coordinate actions -/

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

namespace Product
variable (h : Product p s π) [DecidableEq ι]
    (hx : x ≫ p = 𝟙 _) (ht : t ≫ s = 𝟙 _) (hπ : ∀ i, t ≫ π i = x)

/-- Keep coordinates in S and set all others to the fixed point. -/
def retain (S : Finset ι) : T ⟶ T :=
  h.lift s (fun j => if j ∈ S then π j else s ≫ x) (by
    intro j
    dsimp only
    split
    · exact h.over _
    rw [Category.assoc,hx,Category.comp_id])

theorem retain_over (S : Finset ι) : h.retain hx S ≫ s = s := h.lift_over ..

theorem retain_proj (S : Finset ι) (j : ι) :
    h.retain hx S ≫ π j = if j ∈ S then π j else s ≫ x := h.lift_proj ..

include ht hπ in
theorem retain_point (S : Finset ι) : t ≫ h.retain hx S = t := by
  apply h.ext
  · rw [Category.assoc,h.retain_over]
  intro j
  rw [Category.assoc,h.retain_proj]
  split
  · rfl
  rw [← Category.assoc,ht,Category.id_comp,hπ]

theorem retain_singleton (i : ι) : h.retain hx {i} = π i ≫ h.axis hx i := by
  apply h.ext
  · rw [h.retain_over,Category.assoc,h.axis_over,h.over]
  intro j
  rw [h.retain_proj,Category.assoc,h.axis_proj]
  by_cases e : j = i
  · subst j
    simp
  simp [e,← Category.assoc,h.over]

include ht hπ in
theorem retain_empty : h.retain hx ∅ = s ≫ t := by
  apply h.ext
  · rw [h.retain_over,Category.assoc,ht,Category.comp_id]
  intro j
  rw [h.retain_proj,if_neg (Finset.notMem_empty j),Category.assoc,hπ]

theorem retain_all [Fintype ι] : h.retain hx Finset.univ = 𝟙 T := by
  apply h.ext
  · rw [h.retain_over,Category.id_comp]
  intro j
  rw [h.retain_proj,if_pos (Finset.mem_univ _),Category.id_comp]

def partialAction (S : Finset ι) : Fundamental t →* Fundamental t :=
  pushFundamental (h.retain hx S) (h.retain_point hx ht hπ S)

theorem partial_empty (g : Fundamental t) : h.partialAction hx ht hπ ∅ g = 1 := by
  have H : t ≫ s ≫ t = t := by rw [← Category.assoc,ht,Category.id_comp]
  unfold partialAction
  convert push_const ht t H g using 3
  exact h.retain_empty hx ht hπ

theorem partial_all [Fintype ι] (g : Fundamental t) :
    h.partialAction hx ht hπ Finset.univ g = g := by
  unfold partialAction
  convert push_id g using 3
  exact h.retain_all hx

theorem partial_singleton (i : ι) (g : Fundamental t) :
    h.partialAction hx ht hπ {i} g =
      pushFundamental (h.axis hx i) (h.axis_point hx ht hπ i)
        (pushFundamental (π i) (hπ i) g) :=
  (push_paste _ _ _ _ _ (h.retain_point hx ht hπ _) (h.retain_singleton hx _).symm g).symm

variable [IsAlgClosed k] [Smooth s] (e : k →+* ℂ)

include e in
theorem partial_insert (S : Finset ι) (i : ι) (hi : i ∉ S) (g : Fundamental t) :
    h.partialAction hx ht hπ (insert i S) g =
      h.partialAction hx ht hπ {i} g * h.partialAction hx ht hπ S g := by
  apply h.separate ht hπ e _ _ _ (h.retain_over ..) (h.retain_over ..) (h.retain_over ..)
  intro j
  simp only [h.retain_proj,Finset.mem_singleton,Finset.mem_insert]
  by_cases hj : j = i
  · subst j
    exact Or.inl (by simp [hi])
  exact Or.inr (by simp [hj])

end Product

end
end ConjectureE.BrauerGeometry.Ordered
