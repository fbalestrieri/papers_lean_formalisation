import ConjectureE.GeometricCohomology.ExcisiveSquare

/-! # Excision for actual singular cohomology in positive degrees -/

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

namespace Square

variable (q : Square i j f)

theorem surjective (K : Type) [CommRing K] (n : ℕ) :
    Function.Surjective (q.toPair.onRel K n) := by
  intro z
  obtain ⟨x,rfl⟩ := (rBoundaries (push j) K n).mkQ_surjective z
  obtain ⟨u,hi,hf⟩ := q.extend (u := x.val) x.property.2
  have hd : deriv (deriv u) = 0 := Cohomology.d_d u _ _
  have hx : deriv x.val = 0 := x.property.1
  obtain ⟨v,hvi,hvf,hv⟩ := q.primitive hd
    (by rw [cut_deriv,hi,deriv,map_zero]) (by rw [cut_deriv,hf,hx])
  have hr : u-v ∈ Roc i K n := by
    constructor
    · change Cohomology.d (chains X) K n (n+1) (u-v) = 0
      rw [map_sub,sub_eq_zero]
      exact hv.symm
    · change cut i K n (u-v) = 0
      rw [map_sub,hi,hvi,sub_zero]
  refine ⟨rCls ⟨_,hr⟩,?_⟩
  apply congrArg rCls
  apply Subtype.ext
  change cut f K n (u-v) = x.val
  rw [map_sub,hf,hvf,sub_zero]

theorem injective (K : Type) [CommRing K] (n : ℕ) :
    Function.Injective (q.toPair.onRel K (n+1)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,rfl⟩ := (rBoundaries (push i) K (n+1)).mkQ_surjective z
  have hr := (rCls_zero (q.toPair.onCycles K (n+1) x)).mp hz
  rw [Nat.add_sub_cancel] at hr
  obtain ⟨y,hy,he⟩ := hr
  change deriv y = cut f K (n+1) x.val at he
  obtain ⟨u,hi,hf⟩ := q.extend (u := y) hy
  have hd : deriv (x.val - deriv u) = 0 := by
    rw [deriv,map_sub,show Cohomology.d (chains X) K _ _ x.val = 0 from x.property.1,
      deriv,Cohomology.d_d,sub_zero]
  have hi' : cut i K _ (x.val - deriv u) = 0 := by
    rw [map_sub,cut_deriv,hi,deriv,map_zero,
      show cut i K _ x.val = 0 from x.property.2,sub_zero]
  obtain ⟨v,hv,_,he'⟩ := q.primitive hd hi'
    (by rw [map_sub,cut_deriv,hf,he,sub_self])
  apply (rCls_zero x).mpr
  rw [Nat.add_sub_cancel]
  refine ⟨v+u,?_,?_⟩
  · change cut i K n (v+u) = 0
    rw [map_add,hv,hi,add_zero]
  · rw [map_add]
    exact (eq_sub_iff_add_eq.mp he')

/-- Removing the closed complement of Y from both X and A preserves
relative cohomology. The coefficients are any commutative ring. -/
theorem excision (K : Type) [CommRing K] (n : ℕ) :
    Function.Bijective (q.toPair.onRel K (n+1)) :=
  ⟨q.injective K n,q.surjective K (n+1)⟩

end Square

end Node.Excision

end
end ConjectureE.GeometricCohomology
