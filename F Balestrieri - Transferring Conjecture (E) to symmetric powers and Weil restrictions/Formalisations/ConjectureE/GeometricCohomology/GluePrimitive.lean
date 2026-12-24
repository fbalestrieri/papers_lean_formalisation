import ConjectureE.GeometricCohomology.SingularExcision

/-! # Gluing cochain primitives across a two-open cover -/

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

theorem deriv_add (u v : SC X K n) : deriv (u+v) = deriv u + deriv v := map_add _ _ _
theorem deriv_sub (u v : SC X K n) : deriv (u-v) = deriv u - deriv v := map_sub _ _ _
theorem deriv_deriv (u : SC X K n) : deriv (deriv u) = 0 := Cohomology.d_d u _ _

theorem square_cut (w : k ≫ i = j ≫ f) (u : SC X K n) :
    cut k K n (cut i K n u) = cut j K n (cut f K n u) := by
  rw [← cut_comp,w,cut_comp]

namespace Square

variable (q : Square i j f)
include q

/-- Two cochains agreeing over the intersection extend to a global
cochain. No cocycle assertion is made for this arbitrary extension. -/
theorem glue (w : k ≫ i = j ≫ f) {u : SC A K n} {v : SC Y K n}
    (huv : cut k K n u = cut j K n v) :
    ∃ x : SC X K n, cut i K n x = u ∧ cut f K n x = v := by
  obtain ⟨x,hx⟩ := extend_singular q.emb.injective K n u
  change cut i K n x = u at hx
  have he : cut j K n (v - cut f K n x) = 0 := by
    rw [map_sub,← square_cut w,hx,huv,sub_self]
  obtain ⟨z,hz,hz'⟩ := q.extend he
  exact ⟨x+z,by rw [map_add,hx,hz,add_zero],by rw [map_add,hz',add_sub_cancel]⟩

theorem global_primitive (w : k ≫ i = j ≫ f)
    {x : SC X K (n+1)} (hx : deriv x = 0)
    {u : SC A K n} {v : SC Y K n}
    (hu : deriv u = cut i K _ x) (hv : deriv v = cut f K _ x)
    (huv : cut k K n u = cut j K n v) :
    ∃ y : SC X K n, deriv y = x := by
  obtain ⟨y,hi,hf⟩ := q.glue w huv
  have hd : deriv (x - deriv y) = 0 := by rw [deriv_sub,hx,deriv_deriv,sub_zero]
  obtain ⟨z,_,_,hz⟩ := q.primitive hd
    (by rw [map_sub,cut_deriv,hi,hu,sub_self])
    (by rw [map_sub,cut_deriv,hf,hv,sub_self])
  exact ⟨z+y,by rw [deriv_add,hz,sub_add_cancel]⟩

/-- If the difference of primitives is a coboundary on the intersection,
adjust the first primitive to secure agreement before gluing. -/
theorem correct (w : k ≫ i = j ≫ f) (hk : Function.Injective k)
    {x : SC X K (n+2)} (hx : deriv x = 0)
    {u : SC A K (n+1)} {v : SC Y K (n+1)}
    (hu : deriv u = cut i K _ x) (hv : deriv v = cut f K _ x)
    (z : SC B K n) (hz : deriv z = cut k K _ u - cut j K _ v) :
    ∃ y : SC X K (n+1), deriv y = x := by
  obtain ⟨a,ha⟩ := extend_singular hk K n z
  change cut k K n a = z at ha
  exact q.global_primitive w hx (u := u - deriv a) (by rw [deriv_sub,deriv_deriv,sub_zero,hu])
    hv (by rw [map_sub,cut_deriv,ha,hz,sub_sub_cancel])

end Square

end Node.Excision

end
end ConjectureE.GeometricCohomology
