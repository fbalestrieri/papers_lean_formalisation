import ConjectureE.GeometricCohomology.GluePrimitive

/-! # Suspending a singular cycle across two contractible opens -/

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

abbrev Chain (X : TopCat.{0}) (n : ℕ) := ↥((chains X).X n)

abbrev boundary (x : Chain X (n+1)) : Chain X n := ((chains X).d (n+1) n).hom x

abbrev send (f : Y ⟶ X) (x : Chain Y n) : Chain X n := ((push f).f n).hom x

theorem send_comp (g : Z ⟶ Y) (f : Y ⟶ X) (x : Chain Z n) :
    send f (send g x) = send (g ≫ f) x := by
  rw [send,send,send,push,push,push,CategoryTheory.Functor.map_comp]
  rfl

theorem boundary_send (f : Y ⟶ X) (x : Chain Y (n+1)) :
    boundary (send f x) = send f (boundary x) := by
  rw [boundary,send,← LinearMap.comp_apply,← ModuleCat.hom_comp,(push f).comm]
  rfl

/-- Fillings on the two sides of the equator. -/
structure Caps (k : B ⟶ A) (j : B ⟶ Y) (z : Chain B n) where
  left : Chain A (n+1)
  right : Chain Y (n+1)
  on_left : boundary left = send k z
  on_right : boundary right = send j z

variable {z : Chain B n}

/-- The two lifted boundaries cancel with opposite signs. -/
def Caps.suspension (c : Caps k j z) (w : k ≫ i = j ≫ f) :
    cycles (chains X) (n+1) :=
  ⟨send i c.left - send f c.right,by
    change boundary (send i c.left - send f c.right) = 0
    rw [boundary,map_sub]
    change boundary (send i c.left) - boundary (send f c.right) = 0
    rw [boundary_send,boundary_send,c.on_left,c.on_right,send_comp,send_comp,w,sub_self]⟩

theorem Caps.evaluate (c : Caps k j z) (w : k ≫ i = j ≫ f)
    {x : SC X K (n+1)} {u : SC A K n} {v : SC Y K n}
    (hu : deriv u = cut i K _ x) (hv : deriv v = cut f K _ x) :
    x (c.suspension w).val = (cut k K n u - cut j K n v) z := by
  have he : x (send i c.left) = u (boundary c.left) :=
    (DFunLike.congr_fun hu c.left).symm
  have he' : x (send f c.right) = v (boundary c.right) :=
    (DFunLike.congr_fun hv c.right).symm
  change x (send i c.left - send f c.right) = _
  rw [map_sub,he,he',c.on_left,c.on_right]
  rfl

theorem local_primitive [ContractibleSpace Y] (f : Y ⟶ X) {x : SC X K (n+1)}
    (hx : deriv x = 0) : ∃ v : SC Y K n, deriv v = cut f K _ x := by
  haveI := contractible_zero Y K n
  exact exact_of_vanishing (n := n) (x := cut f K _ x)
    (show deriv _ = 0 by rw [← cut_deriv,hx,map_zero])

theorem difference_cycle (w : k ≫ i = j ≫ f)
    {x : SC X K (n+1)} {u : SC A K n} {v : SC Y K n}
    (hu : deriv u = cut i K _ x) (hv : deriv v = cut f K _ x) :
    deriv (cut k K n u - cut j K n v) = 0 := by
  rw [deriv_sub,← cut_deriv,← cut_deriv,hu,hv,square_cut w,sub_self]

end Node.Excision

end
end ConjectureE.GeometricCohomology
