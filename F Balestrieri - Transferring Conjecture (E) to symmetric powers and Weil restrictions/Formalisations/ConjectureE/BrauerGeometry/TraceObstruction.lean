import ConjectureE.BrauerGeometry.TraceDetection
import ConjectureE.BrauerGeometry.TracePrimitive

/-! # The symmetric group obstruction on the ordered open -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open Equiv
variable [CharZero k] {U : X.Etale} {s : U.left ⟶ space k} {p : Y ⟶ space k}
  {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι} {r : Perm ι → (U ⟶ U)}

/-- The order-two and commuting relations suffice to test a constant cocycle.
Only the inertia of a single transposition is needed. -/
def Tests (r : Perm ι → (U ⟶ U)) (s : U.left ⟶ space k) (i j : ι) : Prop :=
  ∀ β : Perm ι, (β = 1 ∨ ∃ l m, β = swap l m ∧ l ≠ m ∧ l ≠ i ∧ l ≠ j ∧ m ≠ i ∧ m ≠ j) →
    ∃ (D : TwoStep k) (v : space D.outer.E ⟶ U.left),
      v ≫ s = spec (algebraMap k D.outer.E) ∧
      v ≫ (r (swap i j)).left = spec D.outer.τ.toAlgHom.toRingHom ≫ v ∧
      v ≫ (r β).left = spec D.υ.toAlgHom.toRingHom ≫ v

theorem kill_symmetric (hp : Variety p) (u : Brauer.Br Y) (o : X ⟶ Y)
    (e : U.hom ≫ o ≫ p = s) (hij : i ≠ j)
    (h1 : r 1 = 𝟙 U) (hm : ∀ g h, r (g*h) = r g ≫ r h)
    (hr : ∀ g, (r g).left ≫ s = s) (ht : Tests r s i j)
    (z : integers X ⟶ two (multiplicativeGroup X))
    (hz : classOf.{0} z = (brauerPullback o u).val)
    (c : Perm ι → Perm ι → Additive kˣ)
    (h : HasDefect (multiplicativeGroup X) r (value z U)
      (fun a b => constantUnit U s (c a b)))
    (hc : Function.Injective (constantUnit U s))
    (h₀ : brauerPullback U.hom (brauerPullback o u) = 0) :
    HasDefect (multiplicativeGroup X) r (value z U) 0 := by
  have cy (g l m : Perm ι) : c l m + c g (l*m) = c g l + c (g*l) m := by
    apply hc
    rw [map_add,map_add]
    have eq := h.cocycle hm g l m
    rw [constantUnit_fixed (hr g)] at eq
    exact eq
  have test (β : Perm ι) (hβ : β = 1 ∨ ∃ l m,
      β = swap l m ∧ l ≠ m ∧ l ≠ i ∧ l ≠ j ∧ m ≠ i ∧ m ≠ j)
      (htwo : β * β = 1) (hcomm : Commute (swap i j) β) :
      (∃ t, t + t = c (swap i j) (swap i j) + c 1 1) ∧
      c (swap i j) β - c β (swap i j) = 0 := by
    obtain ⟨D,v,hv,hδ,hγ⟩ := ht β hβ
    have H := pair_of_defect h h1 _ _ (swap_mul_self i j) htwo hcomm
    rw [← map_add,← map_sub,← map_add] at H
    exact D.detect hp u o e z hz H v hv hδ hγ h₀
  obtain ⟨a,ha⟩ := symmetric_primitive hij c cy
    (test 1 (.inl rfl) (one_mul _) (Commute.one_right _)).1
    (fun l m hli hlj hmi hmj hlm => (sub_eq_zero.mp (test (swap l m)
      (.inr ⟨_,_,rfl,hlm,hli,hlj,hmi,hmj⟩) (swap_mul_self _ _)
      (Perm.disjoint_swap_swap (by simp [hli,hlj,hmi,hmj,hlm,hij])).commute.symm).2).symm)
  apply h.kill (fun g => constantUnit U s (a g))
  intro g l
  rw [constantUnit_fixed (hr g),← map_add,← map_sub,ha]

end
end ConjectureE.BrauerGeometry.Trace
