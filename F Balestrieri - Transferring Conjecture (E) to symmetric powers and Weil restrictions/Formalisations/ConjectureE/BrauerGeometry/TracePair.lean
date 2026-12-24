import ConjectureE.SheafLift.ResolutionMaps

/-! # Inertia and commuting obstructions of a lifted class -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open SheafLift
noncomputable section
local notation "Ab" => SheafLift.Ab

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

variable {D : Ab X} {U : X.Etale} {δ γ : U ⟶ U} {z : Sec (two D) U} {a b d : Sec D U}

/-- The two relevant components of a two-cocycle along an involution δ
and an element γ commuting with δ. -/
def PairDefect (D : Ab X) (δ γ : U ⟶ U) (z : Sec (two D) U) (a b d : Sec D U) : Prop :=
  ∃ (y : Sec (one D) U) (p q : Sec (mid D) U),
    atTest (last D) U y = z ∧
    atTest (step D) U p = res (one D) δ y - y ∧
    atTest (step D) U q = res (one D) γ y - y ∧
    atTest (Injective.ι D) U a = p + res (mid D) δ p ∧
    atTest (Injective.ι D) U d = q + res (mid D) γ q ∧
    atTest (Injective.ι D) U b = p + res (mid D) δ q - (q + res (mid D) γ p)

theorem pair_of_defect {G : Type} [Group G] {r : G → (U ⟶ U)} {c : G → G → Sec D U}
    (h : HasDefect D r z c) (h1 : r 1 = 𝟙 U)
    (s t : G) (hs : s * s = 1) (ht : t * t = 1) (hc : Commute s t) :
    PairDefect D (r s) (r t) z (c s s + c 1 1) (c s t - c t s) (c t t + c 1 1) := by
  obtain ⟨y,d,hy,hd,e⟩ := h
  refine ⟨y,d s,d t,hy,hd _,hd _,?_,?_,?_⟩
  · rw [map_add,e,e,hs,one_mul,h1,res_id]
    abel
  · rw [map_add,e,e,ht,one_mul,h1,res_id]
    abel
  rw [map_sub,e,e,hc.eq,sub_sub_sub_cancel_right]

theorem PairDefect.push {D' : Ab Y} {V : Y.Etale} {δ' γ' : V ⟶ V}
    (h : PairDefect D δ γ z a b d)
    (m : ChainMap D U D' V) (hs : m.Square m δ δ') (ht : m.Square m γ γ') :
    PairDefect D' δ' γ' (m.second z) (m.coeff a) (m.coeff b) (m.coeff d) := by
  obtain ⟨y,p,q,hy,hp,hq,ha,hd,hb⟩ := h
  exact ⟨m.first y,m.zero p,m.zero q,by rw [← m.last_comm,hy],
    by rw [← m.step_comm,hp,map_sub,hs.first],
    by rw [← m.step_comm,hq,map_sub,ht.first],
    by rw [← m.inc,ha,map_add,hs.zero],
    by rw [← m.inc,hd,map_add,ht.zero],
    by rw [← m.inc,hb,map_sub,map_add,map_add,hs.zero,ht.zero]⟩

theorem first_primitive (surj : Function.Surjective (atTest (proj D) U))
    (y : Sec (one D) U) (hy : atTest (last D) U y = 0) :
    ∃ t, atTest (step D) U t = y := by
  obtain ⟨p,hp⟩ := exact_at (nextObj D) U y hy
  obtain ⟨a,rfl⟩ := surj p
  exact ⟨a,hp⟩

end
end ConjectureE.BrauerGeometry.Trace
