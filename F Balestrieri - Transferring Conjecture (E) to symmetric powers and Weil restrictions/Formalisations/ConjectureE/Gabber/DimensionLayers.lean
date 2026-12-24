import ConjectureE.Gabber.CoherentOnAffine

/-! # Controlling the highest-dimensional points of closed loci -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

open TopologicalSpace Order

/-- The part of an open still uncovered has dimension strictly below d. -/
def Below (V W : X.Opens) (d : ℕ) : Prop :=
  ∀ x : X, x ∈ V → x ∉ W → height x < d

def layer (V W : X.Opens) (d : ℕ) : Set X :=
  {x : X | x ∈ V ∧ x ∉ W ∧ height x = d}

variable {d : ℕ}

attribute [local instance] specializationOrder in
theorem Below.finite [NoetherianSpace X] (h : Below V W (d+1)) :
    (layer V W d).Finite := by
  obtain ⟨S,hS,hc,hi,e⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible W.isOpen.isClosed_compl
  haveI := hS.to_subtype
  let g : S → X := fun s => (hi s.val s.property).genericPoint
  apply (Set.finite_range g).subset
  rintro x ⟨hx,hw,hx'⟩
  obtain ⟨s,hs,hxs⟩ := Set.mem_sUnion.mp (e ▸ (show x ∈ (W : Set X)ᶜ from hw) : x ∈ ⋃₀ S)
  let t : S := ⟨s,hs⟩
  have ht : IsGenericPoint (g t) s := (hi s hs).isGenericPoint_genericPoint (hc s hs)
  have he := ht.specializes hxs
  have hn : g t ∉ W := by
    change g t ∈ (W : Set X)ᶜ
    rw [e]; exact Set.mem_sUnion.mpr ⟨s,hs,ht.mem⟩
  have hh := h _ (he.mem_open V.isOpen hx) hn
  rw [Nat.cast_add,Nat.cast_one,ENat.lt_coe_add_one_iff] at hh
  refine ⟨t,?_⟩
  by_contra ne
  have lt : x < g t := lt_of_le_of_ne (Scheme.le_iff_specializes.mpr he) (Ne.symm ne)
  have hz := height_strictMono lt (by rw [hx']; exact ENat.coe_lt_top _)
  exact (not_lt_of_ge hh) (hx' ▸ hz)

theorem Below.improve {U : X.Opens} (h : Below V W (d+1)) (hU : layer V W d ⊆ U) :
    Below V (W ⊔ U) d := by
  intro t ht hn
  have hw : t ∉ W := fun e => hn (Or.inl e)
  have he := h t ht hw
  rw [Nat.cast_add,Nat.cast_one,ENat.lt_coe_add_one_iff] at he
  exact he.lt_of_ne (fun eq => hn (Or.inr (hU ⟨ht,hw,eq⟩)))

theorem Below.zero (h : Below V W 0) : V ≤ W := by
  intro t ht
  by_contra hn
  exact (not_lt_of_ge (by simp)) (h _ ht hn)

theorem Below.mono {l : ℕ} (h : Below V W d) (e : d ≤ l) : Below V W l :=
  fun x hv hw => (h x hv hw).trans_le (Nat.cast_le.mpr e)

attribute [local instance] specializationOrder in
theorem height_bound {k : Type} [Field k] [Infinite k] [IrreducibleSpace X]
    (p : X ⟶ space k) [Smooth p] : ∃ d : ℕ, ∀ V W : X.Opens, Below V W d := by
  obtain ⟨d,hd⟩ := SmoothDimension.global_dimension p
  have he := SmoothDimension.field_dimension (n := d) p
  rw [topologicalKrullDim,krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))] at he
  refine ⟨d+1,fun _ _ x _ _ => ?_⟩
  rw [Nat.cast_add,Nat.cast_one,ENat.lt_coe_add_one_iff]
  apply WithBot.coe_le_coe.mp
  rw [WithBot.coe_natCast,← he]
  exact height_le_krullDim x

end Twist

end
end ConjectureE.Gabber
