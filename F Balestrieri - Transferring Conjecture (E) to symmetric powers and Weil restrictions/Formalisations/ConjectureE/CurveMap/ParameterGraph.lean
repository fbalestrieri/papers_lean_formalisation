import ConjectureE.CurveMap.RationalParameter

/-! # The graph of a parameter on a proper curve

Complete an open graph over the product with the affine line.
Properness of the original curve makes the projection to the line finite.
A second completion over the curve gives a finite birational morphism.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ConjectureEGeometry
open ConjectureEGeometry.PrincipalOrders ConjectureEGeometry.ChowFiniteOrder
namespace ConjectureE.CurveMap
open Family
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance] line_ft

/-- Local quasi-finiteness prevents an entire curve being mapped to a point. -/
theorem curve_nonconstant (C : Curve.{u}) {X : Scheme.{u}} (g : C.scheme ⟶ X)
    [LocallyQuasiFinite g] : ¬ (Set.range g).Subsingleton := by
  intro hc
  let y := g (genericPoint C.scheme)
  have he : g ⁻¹' ({y} : Set X) = Set.univ := Set.eq_univ_of_forall (fun x =>
    hc (Set.mem_range_self x) (Set.mem_range_self (genericPoint C.scheme)))
  have h := g.isDiscrete_preimage_singleton y
  rw [he] at h
  haveI : DiscreteTopology C.scheme := isDiscrete_univ_iff.mp h
  have hd := topologicalKrullDim_zero_of_discreteTopology C.scheme
  rw [C.dimension] at hd
  norm_num at hd

theorem nonconstant_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ¬ (Set.range (f ≫ g)).Subsingleton) : ¬ (Set.range g).Subsingleton := by
  intro hc
  apply h
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact hc (Set.mem_range_self (f x)) (Set.mem_range_self (f y))

theorem nonconstant_of_surjective {X : Scheme.{u}} (D : Curve.{u})
    (g : X ⟶ D.scheme) [Surjective g] : ¬ (Set.range g).Subsingleton := by
  intro h
  apply curve_nonconstant D (𝟙 _)
  intro x _ y _
  exact h (g.surjective x) (g.surjective y)

variable {k : Type u} [Field k] [CharZero k] {C W : Curve.{u}}
    (p : C.scheme ⟶ Spec (.of k)) [IsProper p]

/-- The parameter graph has an integral completion finite over the
line and birational to C. -/
theorem complete_graph (i : W.scheme ⟶ C.scheme) [IsOpenImmersion i]
    (t : W.scheme ⟶ line k) [IsDominant t] (h : t ≫ lineBase k = i ≫ p) :
    ∃ (D : Curve.{u}) (j : W.scheme ⟶ D.scheme) (q : D.scheme ⟶ line k)
      (b : D.scheme ⟶ C.scheme), IsOpenImmersion j ∧ IsFinite q ∧ Surjective q ∧
      j ≫ b = i ∧ j ≫ q = t ∧ b ≫ p = q ≫ lineBase k := by
  let Y := pullback p (lineBase k)
  let a := pullback.fst p (lineBase k)
  let d := pullback.snd p (lineBase k)
  let g : W.scheme ⟶ Y := pullback.lift i t h.symm
  have ga : g ≫ a = i := pullback.lift_fst _ _ _
  have gd : g ≫ d = t := pullback.lift_snd _ _ _
  haveI : LocallyOfFiniteType (g ≫ a) := by rw [ga]; infer_instance
  haveI : IsSeparated (g ≫ a) := by rw [ga]; infer_instance
  haveI : LocallyQuasiFinite (g ≫ a) := by rw [ga]; infer_instance
  haveI := locallyOfFiniteType_of_comp g a
  haveI := IsSeparated.of_comp g a
  haveI := LocallyQuasiFinite.of_comp g a
  obtain ⟨D,j,m,hj,hm,he⟩ := complete W g (d ≫ lineBase k) (curve_nonconstant W g)
  have e : j ≫ m ≫ d = t := by rw [← Category.assoc, he, gd]
  haveI : IsDominant (j ≫ m ≫ d) := by rw [e]; infer_instance
  haveI := IsDominant.of_comp j (m ≫ d)
  haveI := surjective_of_isDominant_of_isClosed_range (m ≫ d) (m ≫ d).isClosedMap.isClosed_range
  haveI := ChowCurveImage.isFinite_of_nonconstant D (m ≫ d)
    (nonconstant_of_surjective (lineCurve k) (m ≫ d))
  refine ⟨D, j, m ≫ d, m ≫ a, hj, inferInstance, inferInstance, ?_, e, ?_⟩
  · rw [← Category.assoc, he, ga]
  · rw [Category.assoc, Category.assoc, show a ≫ p = d ≫ lineBase k from pullback.condition]

include p in
/-- The extension from an open subcurve into C factors through an
open immersion and a finite surjective morphism to C. -/
theorem complete_birational {D : Curve.{u}}
    (j : W.scheme ⟶ D.scheme) [IsOpenImmersion j]
    (b : D.scheme ⟶ C.scheme) [LocallyOfFiniteType b] [IsSeparated b]
    [IsOpenImmersion (j ≫ b)] :
    ∃ (N : Curve.{u}) (v : D.scheme ⟶ N.scheme) (m : N.scheme ⟶ C.scheme),
      IsOpenImmersion v ∧ IsFinite m ∧ Surjective m ∧ v ≫ m = b := by
  obtain ⟨N,v,m,hv,hm,he⟩ := complete D b p
    (nonconstant_of_comp j b (curve_nonconstant W (j ≫ b)))
  haveI : IsDominant ((j ≫ v) ≫ m) := by
    rw [Category.assoc, he]
    exact open_dominant _
  haveI := IsDominant.of_comp (j ≫ v) m
  exact ⟨N,v,m,hv,hm,
    surjective_of_isDominant_of_isClosed_range m m.isClosedMap.isClosed_range,he⟩

theorem pull_birational {A B Z : Scheme.{u}} [IsIntegral A] [IsIntegral B] [IsIntegral Z]
    (j : A ⟶ B) [IsOpenImmersion j] (m : B ⟶ Z) [IsDominant m]
    [IsOpenImmersion (j ≫ m)] : Function.Bijective (pull m) := by
  haveI := open_dominant j
  have h := pull_open_bijective (j ≫ m)
  rw [pull_comp] at h
  refine ⟨(pull m).injective, fun x => ?_⟩
  obtain ⟨y,hy⟩ := h.surjective (pull j x)
  exact ⟨y, (pull j).injective hy⟩

include p in
/-- Under a finite birational morphism, pushforward of the pullback of
a rational function's divisor recovers its divisor downstairs. -/
theorem birational_principal {N : Curve.{u}} {A : Scheme.{u}} [IsIntegral A]
    (j : A ⟶ N.scheme) [IsOpenImmersion j]
    (m : N.scheme ⟶ C.scheme) [IsFinite m] [Surjective m] [IsOpenImmersion (j ≫ m)]
    (f : C.scheme.functionFieldˣ) :
    ZeroCycles.pushforward m (Chow.principalDivisor N (Units.map (pull m) f)) =
      Chow.principalDivisor C f := by
  letI := curveFieldAlgebra m
  haveI := curveField_finite m
  let K := C.scheme.functionField
  let F := N.scheme.functionField
  have h : Module.finrank K F = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr (pull_birational j m)
  rw [finite_curve_push_principal m p]
  apply congrArg (Chow.principalDivisor C)
  apply Units.ext
  change Algebra.norm K (algebraMap K F f.val) = f.val
  rw [Algebra.norm_algebraMap, h, pow_one]

end
end ConjectureE.CurveMap
