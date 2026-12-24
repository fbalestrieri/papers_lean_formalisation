import ConjectureE.GeometricCohomology.AxialCycle

/-! # Cohomological suspension and surjectivity of evaluation -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Excision

open CategoryTheory AlgebraicTopology

open scoped Simplicial
open Cohomology Subdivision
variable {K : Type} [CommRing K] {n : ℕ}
    {X Y Z A B C : TopCat.{0}}
    {i : A ⟶ X} {j : B ⟶ Y} {f : Y ⟶ X}

variable {k : B ⟶ A}

namespace Square
variable (q : Square i j f) (w : k ≫ i = j ≫ f)
include q w

/-- A cocycle on the equator is the difference of primitives of
a global cocycle on the two open sets. -/
theorem suspension_lift (hk : Function.Injective k)
    {r : SC B K n} (hr : deriv r = 0) :
    ∃ (x : SC X K (n+1)) (u : SC A K n) (v : SC Y K n),
      deriv x = 0 ∧ deriv u = cut i K _ x ∧ deriv v = cut f K _ x ∧
        cut k K n u - cut j K n v = r := by
  obtain ⟨u,hu⟩ := extend_singular hk K n r
  change cut k K n u = r at hu
  have he : cut k K (n+1) (deriv u) = cut j K (n+1) 0 := by
    rw [cut_deriv,hu,hr,map_zero]
  obtain ⟨x,hi,hf⟩ := q.glue w he
  obtain ⟨y,hyi,hyf,hy⟩ := q.primitive (deriv_deriv x)
    (by rw [cut_deriv,hi,deriv_deriv]) (by rw [cut_deriv,hf,deriv,map_zero])
  exact ⟨x-y,u,0,by rw [deriv_sub,hy,sub_self],by rw [map_sub,hi,hyi,sub_zero],
    by rw [map_sub,hf,hyf,sub_zero,deriv,map_zero],by rw [map_zero,sub_zero,hu]⟩

theorem suspension_hit (hk : Function.Injective k)
    {z : Chain B n} (c : Caps k j z) {r : SC B K n} (hr : deriv r = 0) :
    ∃ x : Singular X K (n+1), evaluate K (c.suspension w) x = r z := by
  obtain ⟨x,u,v,hx,hu,hv,he⟩ := q.suspension_lift w hk hr
  exact ⟨cls ⟨x,hx⟩,(c.evaluate w hu hv).trans (DFunLike.congr_fun he z)⟩

end Square

/-- One integral cycle realizing an evaluation isomorphism over every
commutative coefficient ring. -/
def Fundamental {n : ℕ} (z : cycles (chains X) n) : Prop :=
  ∀ (K : Type) [CommRing K], Function.Bijective (evaluate K z)

theorem Square.two_fundamental (q : Square i j f) (w : k ≫ i = j ≫ f)
    (hk : Function.Injective k) [ContractibleSpace A] [ContractibleSpace Y]
    {z : cycles (chains B) 1} (hz : TwoEdges z) (hd : Fundamental z) :
    ∃ c : cycles (chains X) 2, Fundamental c := by
  obtain ⟨u,hu⟩ := (hz.pushforward k).fill
  obtain ⟨v,hv⟩ := (hz.pushforward j).fill
  let c : Caps k j z.val := ⟨u,v,hu,hv⟩
  refine ⟨c.suspension w,fun K _ =>
    ⟨q.suspension_detects w hk c (hd K).1,fun a => ?_⟩⟩
  obtain ⟨x,rfl⟩ := (hd K).2 a
  obtain ⟨r,rfl⟩ := (boundaries (chains B) K 1).mkQ_surjective x
  exact q.suspension_hit w hk c (r := r.val) r.property

end Node.Excision

end
end ConjectureE.GeometricCohomology
