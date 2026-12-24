import ConjectureE.Ultra.UltraGraphBound
import ConjectureE.Ultra.FiniteFixedPoints
import ConjectureE.Ultra.UltraSections

/-! # Rational points of plane curves over ultraproducts of finite fields -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane
open scoped TensorProduct

variable {ι : Type} {U : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)]
    {R : Type} [CommRing R] [Algebra (Product U F)[X] R]
    (b : PowerBasis (Product U F)[X] R) [Algebra (Product U F) R]
    [IsScalarTower (Product U F) (Product U F)[X] R] [IsDomain R]
    [IsDomain (R ⊗[Product U F] R)] [∀ i, Finite (F i)] [CharZero (Product U F)]

include b in
/-- Each principal open of a geometrically integral monogenic curve
over a characteristic-zero ultraproduct of finite fields has a point. -/
theorem plane_point {w : R} (hw : w ≠ 0) :
    ∃ f : R →ₐ[Product U F] Product U F, f w ≠ 0 := by
  obtain ⟨M⟩ := has_model U F b
  obtain ⟨z,hz⟩ := onto U M.S (M.f w)
  have he := M.avoids_ideal hw
  rw [← hz,M.f_x,M.gen,M.frob_mk,M.frob_mk,← map_sub,← map_sub] at he
  let j (i : ι) := (base (F i) (M.S i)).comp C
  have hex : ∀ᶠ i in U, ∃ f : M.S i →+* F i, f.comp (j i) = RingHom.id (F i) ∧ f (z i) ≠ 0 :=
    (outside_pair U he).mono fun i hi => rational_of_congruences (M.basis i) hi
  obtain ⟨g,hg,hn⟩ := sections U j z hex
  have heq : M.f.comp (algebraMap (Product U F) R) = map U j := by
    apply RingHom.ext
    intro a
    obtain ⟨a,rfl⟩ := onto U F a
    rw [RingHom.comp_apply,← base_C,M.f_base,standard_C,map_mk]
    rfl
  have h : (g.comp M.f).comp (algebraMap (Product U F) R) = RingHom.id _ := by
    rw [RingHom.comp_assoc,heq,hg]
  exact ⟨⟨g.comp M.f,fun a => DFunLike.congr_fun h a⟩,
    show g (M.f w) ≠ 0 by rw [← hz]; exact hn⟩

end Plane
end
end ConjectureE.Ultra
