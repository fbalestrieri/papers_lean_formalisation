import ConjectureE.BrauerGeometry.TracePair

/-! # Calculation of the two obstructions in an inertia-fixed splitting -/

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

theorem PairDefect.exact_of_fixed (h : PairDefect D δ γ z a b d)
    (surj : Function.Surjective (atTest (proj D) U))
    (hδ : δ ≫ δ = 𝟙 U) (hγ : γ ≫ γ = 𝟙 U) (hc : δ ≫ γ = γ ≫ δ)
    (v : Sec (one D) U)
    (hv : atTest (last D) U v = z)
    (ev : res (one D) δ v = v) (eu : res (one D) γ v = v) :
    ∃ r s : Sec D U, a = r + res D δ r ∧ d = s + res D γ s ∧
        b = r + res D δ s - (s + res D γ r) := by
  obtain ⟨y,p,q,hy,hp,hq,ha,hd,hb⟩ := h
  obtain ⟨w,hw⟩ := first_primitive surj (y - v) (by rw [map_sub,hy,hv,sub_self])
  obtain ⟨r,hr⟩ := step_exact D (p - (res (mid D) δ w - w)) (by
    rw [map_sub,map_sub,natural,hp,hw,map_sub,ev]
    abel)
  obtain ⟨s,hs⟩ := step_exact D (q - (res (mid D) γ w - w)) (by
    rw [map_sub,map_sub,natural,hq,hw,map_sub,eu]
    abel)
  refine ⟨r,s,?_,?_,?_⟩
  · apply atTest_injective (Injective.ι D) U
    rw [ha,map_add,natural,hr,map_sub,map_sub,res_comp,hδ,res_id]
    abel
  · apply atTest_injective (Injective.ι D) U
    rw [hd,map_add,natural,hs,map_sub,map_sub,res_comp,hγ,res_id]
    abel
  apply atTest_injective (Injective.ι D) U
  rw [hb,map_sub,map_add,map_add,natural,natural,hr,hs]
  simp only [map_sub,res_comp,hc]
  abel

theorem PairDefect.exact_of_lift {z₀ : Sec (two D) (Brauer.topTest X)} (i : U ⟶ Brauer.topTest X)
    (h : PairDefect D δ γ (res _ i z₀) a b d)
    (surj : Function.Surjective (atTest (proj D) U))
    (hδ : δ ≫ δ = 𝟙 U) (hγ : γ ≫ γ = 𝟙 U) (hc : δ ≫ γ = γ ≫ δ)
    (lift : Lifts D z₀) :
    ∃ r s : Sec D U, a = r + res D δ r ∧ d = s + res D γ s ∧
        b = r + res D δ s - (s + res D γ r) := by
  obtain ⟨v,hv⟩ := lift
  apply h.exact_of_fixed surj hδ hγ hc (res _ i v)
  · rw [natural,hv]
  · rw [res_comp,(Brauer.terminalTest _).hom_ext (δ ≫ i) i]
  · rw [res_comp,(Brauer.terminalTest _).hom_ext (γ ≫ i) i]

end
end ConjectureE.BrauerGeometry.Trace
