import ConjectureE.GeometricCohomology.TwoEdgeDetector

/-! # Filling two-edge cycles in contractible hemispheres -/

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

theorem send_simplex (i : A ⟶ X) (s : (Sing A) _⦋n⦌) :
    send i (simplex (Sing A) s) = simplex (Sing X) (image i s) :=
  simplex_map (TopCat.toSSet.map i) s

theorem TwoEdges.pushforward {z : cycles (chains A) 1}
    (h : TwoEdges z) (i : A ⟶ X) : TwoEdges (cyclePush (push i) 1 z) := by
  obtain ⟨s,t,he⟩ := h
  refine ⟨image i s,image i t,?_⟩
  change send i z.val = _
  rw [he,send,map_sub]
  exact congrArg₂ (· - ·) (send_simplex i s) (send_simplex i t)

theorem TwoEdges.constant_send {z : cycles (chains X) 1} (h : TwoEdges z) (x : X) :
    send (constant X x) z.val = 0 := by
  obtain ⟨s,t,he⟩ := h
  rw [he,send,map_sub,sub_eq_zero]
  exact (send_simplex (constant X x) s).trans (send_simplex (constant X x) t).symm

/-- Apply the singular chain homotopy of a contraction to the cycle.
The constant end map annihilates the difference of the two edges. -/
theorem TwoEdges.fill [ContractibleSpace X] {z : cycles (chains X) 1}
    (hz : TwoEdges z) : ∃ c : Chain X 2, boundary c = z.val := by
  obtain ⟨x,⟨h⟩⟩ := id_nullhomotopic X
  let H : TopCat.Homotopy (𝟙 X) (constant X x) := h
  let L : Homotopy (push (𝟙 X)) (push (constant X x)) :=
    H.singularChainComplexFunctorObjMap (ModuleCat.of ℤ ℤ)
  refine ⟨(L.hom 1 2).hom z.val,?_⟩
  have he := L.comm 1
  rw [dNext_nat,Homotopy.prevD_chainComplex] at he
  have h₀ : send (𝟙 X) z.val = z.val := by
    rw [send,push,CategoryTheory.Functor.map_id]
    rfl
  have e : send (𝟙 X) z.val =
      (L.hom 0 1).hom (boundary z.val) + boundary ((L.hom 1 2).hom z.val) +
        send (constant X x) z.val :=
    congrArg (fun g : (chains X).X 1 ⟶ (chains X).X 1 => g.hom z.val) he
  rw [h₀,show boundary z.val = 0 from z.property,map_zero,zero_add,hz.constant_send,add_zero] at e
  exact e.symm

end Node.Excision

end
end ConjectureE.GeometricCohomology
