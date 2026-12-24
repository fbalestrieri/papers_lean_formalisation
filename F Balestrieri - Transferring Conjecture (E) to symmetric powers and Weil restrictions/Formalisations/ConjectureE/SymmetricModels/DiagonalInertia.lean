import ConjectureE.SymmetricModels.Ordered
import ConjectureE.SymmetricModels.AbelianCharacters
import ConjectureE.BrauerGeometry.ProductFundamental

/-! # Diagonal inertia forces the action on each sheet to be trivial -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

namespace Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : X ⟶ space k} {s : V ⟶ space k}
  (D : Ordered p s ι)

open EtaleScheme

variable {x : space k ⟶ X} {t : space k ⟶ D.P}
    (hx : x ≫ p = 𝟙 _) (ht : t ≫ D.b = 𝟙 _) (hπ : ∀ l, t ≫ D.π l = x)

include hπ in
theorem reindex_center (σ : Equiv.Perm ι) : t ≫ D.reindex σ = t := by
  apply D.product.ext
  · rw [Category.assoc,D.reindex_over]
  intro i
  rw [Category.assoc,D.reindex_eval,hπ,hπ]

include hx in
theorem reindex_axis (i j : ι) :
    D.product.axis hx i ≫ D.reindex (Equiv.swap i j) = D.product.axis hx j := by
  apply D.product.ext
  · rw [Category.assoc,D.reindex_over,D.product.axis_over,D.product.axis_over]
  intro l
  rw [Category.assoc,D.reindex_eval,D.product.axis_proj,D.product.axis_proj]
  have h : Equiv.swap i j l = i ↔ l = j :=
    (Equiv.swap i j).injective.eq_iff' (Equiv.swap_apply_right i j)
  simp only [h]

def FixedSwap (t : space k ⟶ D.P) (C : Cover D.P) : Prop :=
  ∀ i j : ι, i ≠ j → ∃ b : C.X ⟶ C.X, b ≫ C.p = C.p ≫ D.reindex (Equiv.swap i j) ∧
    ∀ e : space k ⟶ C.X, e ≫ C.p = t → e ≫ b = e

include hx ht hπ

theorem equal_axis (C : Cover D.P) (h : D.FixedSwap t C)
    (i j : ι) (hij : i ≠ j) (g : Fundamental x) :
    onFibre C (pushFundamental (D.product.axis hx i) (D.product.axis_point hx ht hπ i) g) =
    onFibre C (pushFundamental (D.product.axis hx j) (D.product.axis_point hx ht hπ j) g) := by
  let σ := Equiv.swap i j
  have hc : t ≫ D.reindex σ = t := D.reindex_center hπ σ
  obtain ⟨b,hb,hb'⟩ := h i j hij
  rw [← push_paste _ _ _ hc (D.product.axis_point hx ht hπ i)
    (D.product.axis_point hx ht hπ j) (D.reindex_axis hx i j)]
  apply Equiv.ext
  intro y
  apply Subtype.ext
  rw [action_compare _ hc _ (D := C) b hb y _ (hb' _ y.property)]
  exact (hb' _ (onFibre C (pushFundamental _ (D.product.axis_point hx ht hπ i) g) y).property).symm

theorem onFibre_eq_one [IsAlgClosed k] [CharZero k] [Smooth D.b]
    [IsIntegral X] [Smooth p] [QuasiCompact p] [Nontrivial ι]
    (e : k →+* ℂ) (V : FirstVanishes X) (C : Cover D.P) (h : D.FixedSwap t C) :
    onFibre (η := t) C = 1 := by
  apply D.product.trivial e hx ht hπ
  intro i g
  let f := pushFundamental (D.product.axis hx i) (D.product.axis_point hx ht hπ i)
  let ρ := (onFibre C).comp f
  have hk : IsOpen (ρ.ker : Set (Fundamental x)) :=
    (open_kernel C).preimage (continuous_push (D.product.axis hx i)
      (D.product.axis_point hx ht hπ i))
  have comm (a b : Fundamental x) : ρ a * ρ b = ρ b * ρ a := by
    obtain ⟨j,hj⟩ := exists_ne i
    have H := (D.product.commute e hx ht hπ hj.symm a b).map (onFibre C)
    rw [← D.equal_axis hx ht hπ C h i j hj.symm b] at H
    exact H
  exact DFunLike.congr_fun (abelian_trivial p V ρ hk comm) g

theorem trivial_cover [IsAlgClosed k] [CharZero k] [Smooth D.b] [IsIntegral D.P]
    [IsIntegral X] [Smooth p] [QuasiCompact p] [Nontrivial ι]
    (e : k →+* ℂ) (V : FirstVanishes X) (C : Cover D.P) [IsIntegral C.X] (h : D.FixedSwap t C) :
    IsIso C.p := by
  obtain ⟨z⟩ := C.nonempty t
  apply C.iso_of_singleton z
  intro y
  obtain ⟨g,hg⟩ := EtaleScheme.transitive C z y
  rw [D.onFibre_eq_one hx ht hπ e V C h] at hg
  exact hg

end Ordered
end
end ConjectureE.Symmetric
