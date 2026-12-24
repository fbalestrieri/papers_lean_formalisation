import ConjectureE.DivisionTheory.DescentClasses
import ConjectureE.ComparisonTheory.Representative

/-! # First Kummer classes on the Čech nerve of an étale cover -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory
open SheafLift Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ space k} {i : Y ⟶ X}
    {E F : Level k} {n : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
open SheafLift.Spread SheafLift.Spread.Link SheafLift.RootTrace
attribute [local instance] inverse_additive inverse_left
variable {Ω : Type} [Field Ω] {S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω}
    {η : space Ω ⟶ S} {U : X.Etale} {D : Y.Etale} {a : Link i D U}
variable {U₁ : X.Etale} {D₁ : Y.Etale} {b : Link i D₁ U₁}
    {s t : U₁ ⟶ U} {f g : D₁ ⟶ D}

/-- The cocycle on an étale cover associated with a Kummer representative. -/
def Written (s t : U₁ ⟶ U) (x : global (nextObj (μ X n))) (d : Sec (μ X n) U₁) : Prop :=
  ∃ v : Sec (mid (μ X n)) U, atTest (proj (μ X n)) _ v = onTest x U ∧
    atTest (Injective.ι (μ X n)) _ d = res _ s v - res _ t v

theorem written (s t : U₁ ⟶ U) (x : global (nextObj (μ X n)))
    (v : Sec (mid (μ X n)) U) (hv : atTest (proj (μ X n)) _ v = onTest x U) :
    ∃ d, Written s t x d := by
  obtain ⟨d,hd⟩ := exact_at (μ X n) _ (res _ s v - res _ t v)
    (by rw [map_sub,natural,natural,hv,onTest_res,onTest_res,sub_self])
  exact ⟨d,v,hv,hd⟩

namespace Written
variable {x x' : global (nextObj (μ X n))} {d : Sec (μ X n) U₁}

theorem move (H : Written s t x d) (hs : Rel b a s f) (ht : Rel b a t g) :
    Written f g (globalNext n i x) ((b.on n).coeff d) := by
  obtain ⟨v,hv,hd⟩ := H
  refine ⟨(a.on n).zero v,?_,?_⟩
  · rw [Link.on,← nextRoot_proj,hv]
    exact nextRoot_nat n i _ a.eq _ (Link.top i).eq (toTop U) (toTop D) a.eq x
  · rw [← (b.on n).inc,hd,map_sub,(hs.square n).zero,(ht.square n).zero]

theorem coboundary (H : Written s t x d) (hz : first (Brauer.topTest X) n x = 0) :
    ∃ c : Sec (μ X n) U, d = res _ s c - res _ t c := by
  obtain ⟨v,hv,hd⟩ := H
  obtain ⟨z,hz⟩ := (first_zero x).mp hz
  obtain ⟨c,hc⟩ := exact_at (μ X n) U (v - onTest z U)
    (by rw [map_sub,hv,onTest,natural,hz]; exact sub_self _)
  refine ⟨c,atTest_injective (Injective.ι (μ X n)) _ ?_⟩
  rw [hd,map_sub,natural,natural,hc,map_sub,map_sub,onTest_res,onTest_res,sub_sub_sub_cancel_right]

theorem unique [Surjective U.hom] [Surjective (pair s t).left]
    (H : Written s t x d) (K : Written s t x' d) :
    first (Brauer.topTest X) n x = first (Brauer.topTest X) n x' := by
  obtain ⟨v,hv,hd⟩ := H
  obtain ⟨w,hw,he⟩ := K
  haveI : Surjective (toTop U).left := inferInstanceAs (Surjective U.hom)
  have e : s ≫ toTop U = t ≫ toTop U := (Brauer.terminalTest _).hom_ext _ _
  haveI : Surjective (Edges.side (toTop U) s t e).left :=
    inferInstanceAs (Surjective (pair s t).left)
  obtain ⟨z,hz⟩ := Edges.glue e (v - w) (by
    rw [map_sub,map_sub,← sub_eq_zero,sub_sub_sub_comm,← hd,← he,sub_self])
  rw [← sub_eq_zero,← map_sub,first_zero]
  exact ⟨z,res_injective _ (toTop U) (by rw [← natural,hz,map_sub,hv,hw,map_sub])⟩

theorem vanish [Surjective U.hom] [Surjective (pair s t).left]
    (H : Written s t x d) (c : Sec (μ X n) U) (hc : d = res _ s c - res _ t c) :
    first (Brauer.topTest X) n x = 0 := by
  refine (H.unique (x' := 0) ⟨atTest (Injective.ι _) U c,?_,?_⟩).trans (map_zero _)
  · rw [proj_zero,onTest,map_zero]
  rw [hc,map_sub,natural,natural]

end Written

theorem written_of_cocycle [Surjective U.hom] [Surjective (pair s t).left]
    (d : Sec (μ X n) U₁) (h : Edges.Cocycle s t (atTest (Injective.ι (μ X n)) _ d)) :
    ∃ x, Written s t x d := by
  haveI : Surjective (toTop U).left := inferInstanceAs (Surjective U.hom)
  have e : s ≫ toTop U = t ≫ toTop U := (Brauer.terminalTest _).hom_ext _ _
  haveI : Surjective (Edges.side (toTop U) s t e).left :=
    inferInstanceAs (Surjective (pair s t).left)
  obtain ⟨v,hv⟩ := Edges.solve_cover e _ h
  obtain ⟨x,hx⟩ := Edges.glue e (atTest (proj (μ X n)) U v)
    (by rw [← natural,← natural,← sub_eq_zero,← map_sub,hv,proj_zero])
  exact ⟨x,v,hx.symm,hv.symm⟩

theorem standard_pairs (U : X.Etale) : Surjective (pair (left U) (right U)).left := by
  have e : pair (left U) (right U) = 𝟙 _ := by
    simpa only [Category.id_comp] using pair_eta (𝟙 (pairs U))
  rw [e]
  exact inferInstanceAs (Surjective (𝟙 (pairs U).left))

end
end ConjectureE.DivisionTheory
