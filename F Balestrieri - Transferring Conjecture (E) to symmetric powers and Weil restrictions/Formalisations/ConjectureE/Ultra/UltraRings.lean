import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Ultraproducts of families of commutative rings -/

open Filter
namespace ConjectureE.Ultra
noncomputable section

variable {ι : Type} (U : Ultrafilter ι) (R S : ι → Type) [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]

/-- Tuples that vanish on a member of the ultrafilter. -/
def nullIdeal : Ideal (∀ i, R i) where
  carrier := {x | ∀ᶠ i in U, x i = 0}
  add_mem' {x y} hx hy := by
    change ∀ᶠ i in U, x i + y i = 0
    filter_upwards [show ∀ᶠ i in U, x i = 0 from hx, show ∀ᶠ i in U, y i = 0 from hy] with i h k
    rw [h,k,add_zero]
  zero_mem' := Eventually.of_forall fun _ => rfl
  smul_mem' x y hy := by
    change ∀ᶠ i in U, x i * y i = 0
    filter_upwards [show ∀ᶠ i in U, y i = 0 from hy] with i h
    rw [h,mul_zero]

abbrev Product := (∀ i, R i) ⧸ nullIdeal U R

abbrev mk : (∀ i, R i) →+* Product U R := Ideal.Quotient.mk _

theorem onto : Function.Surjective (mk U R) := Ideal.Quotient.mk_surjective

theorem eq_iff {x y : ∀ i, R i} :
    mk U R x = mk U R y ↔ ∀ᶠ i in U, x i = y i := by
  rw [mk,Ideal.Quotient.eq]
  change (∀ᶠ i in U, x i - y i = 0) ↔ _
  simp only [sub_eq_zero]

theorem zero_iff {x : ∀ i, R i} : mk U R x = 0 ↔ ∀ᶠ i in U, x i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem nonzero_iff {x : ∀ i, R i} : mk U R x ≠ 0 ↔ ∀ᶠ i in U, x i ≠ 0 :=
  (not_congr (zero_iff U R)).trans (not_eventually.trans Ultrafilter.frequently_iff_eventually)

instance [∀ i, Nontrivial (R i)] : Nontrivial (Product U R) := by
  have ne : mk U R 1 ≠ 0 := (nonzero_iff U R).mpr (Eventually.of_forall fun _ => one_ne_zero)
  exact ⟨_,_,ne⟩

theorem unit_iff {x : ∀ i, R i} : IsUnit (mk U R x) ↔ ∀ᶠ i in U, IsUnit (x i) := by
  classical
  simp only [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨z,rfl⟩ := onto U R y
    rw [← map_mul,← map_one (mk U R),eq_iff] at h
    exact h.mono fun i e => ⟨z i,e⟩
  intro h
  let y (i : ι) := if h : ∃ t, x i * t = 1 then h.choose else 0
  refine ⟨mk U R y,?_⟩
  rw [← map_mul,← map_one (mk U R),eq_iff]
  filter_upwards [h] with i hi
  change x i * y i = 1
  rw [show y i = hi.choose from dif_pos hi]
  exact hi.choose_spec

instance [∀ i, IsLocalRing (R i)] : IsLocalRing (Product U R) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  obtain ⟨x,rfl⟩ := onto U R x
  rw [← map_one (mk U R),← map_sub,unit_iff,unit_iff,← Ultrafilter.eventually_or]
  exact Eventually.of_forall fun i => IsLocalRing.isUnit_or_isUnit_one_sub_self (x i)

variable (K : ι → Type) [∀ i, Field (K i)]

theorem isField : IsField (Product U K) := by
  refine ⟨exists_pair_ne _,mul_comm,?_⟩
  intro x hx
  obtain ⟨x,rfl⟩ := onto U K x
  exact isUnit_iff_exists_inv.mp ((unit_iff U K).mpr
    ((nonzero_iff U K).mp hx |>.mono fun _ h => isUnit_iff_ne_zero.mpr h))

instance : Field (Product U K) := (isField U K).toField

variable {R S} {A : Type} [CommRing A]

/-- A tuple of ring homomorphisms with common source. -/
def assemble (f : ∀ i, A →+* R i) : A →+* Product U R :=
  (mk U R).comp (Pi.ringHom f)

theorem assemble_apply (f : ∀ i, A →+* R i) (x : A) :
    assemble U f x = mk U R (fun i => f i x) := rfl

/-- Coordinatewise maps descend to the quotient. -/
def map (f : ∀ i, R i →+* S i) : Product U R →+* Product U S :=
  Ideal.Quotient.lift _ (assemble U fun i => (f i).comp (Pi.evalRingHom R i)) fun x h =>
    (zero_iff U S).mpr ((show ∀ᶠ i in U, x i = 0 from h).mono fun i hi => by
      change f i (x i) = 0
      rw [hi,map_zero])

theorem map_mk (f : ∀ i, R i →+* S i) (x : ∀ i, R i) :
    map U f (mk U R x) = mk U S (fun i => f i (x i)) := rfl

theorem map_assemble (f : ∀ i, R i →+* S i) (g : ∀ i, A →+* R i) :
    (map U f).comp (assemble U g) = assemble U (fun i => (f i).comp (g i)) := rfl

theorem map_comp {T : ι → Type} [∀ i, CommRing (T i)]
    (f : ∀ i, S i →+* T i) (g : ∀ i, R i →+* S i) :
    (map U f).comp (map U g) = map U (fun i => (f i).comp (g i)) := by
  apply RingHom.ext
  intro x
  obtain ⟨x,rfl⟩ := onto U R x
  rfl

theorem map_injective (f : ∀ i, R i →+* S i) (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (map U f) := by
  intro x y
  obtain ⟨x,rfl⟩ := onto U R x
  obtain ⟨y,rfl⟩ := onto U R y
  rw [map_mk,map_mk,eq_iff,eq_iff]
  exact fun h => h.mono fun i e => hf i e

theorem map_onto (f : ∀ i, R i →+* S i) (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (map U f) := by
  intro x
  obtain ⟨x,rfl⟩ := onto U S x
  choose y hy using fun i => hf i (x i)
  exact ⟨mk U R y,(eq_iff U S).mpr (Eventually.of_forall hy)⟩

end
end ConjectureE.Ultra
