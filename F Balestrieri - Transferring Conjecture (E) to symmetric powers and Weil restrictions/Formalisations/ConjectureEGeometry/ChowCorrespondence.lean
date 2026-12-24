import ConjectureEGeometry.ChowFiniteCurveNorm
import ConjectureEGeometry.ChowCurveImage

/-! # Finite pushforward preserves rational equivalence

The restriction of a finite morphism to an embedded integral curve cannot
contract it. The norm formula on its scheme-theoretic image therefore proves
that pushforward preserves principal relations in characteristic zero.
-/
open AlgebraicGeometry CategoryTheory Set
namespace ConjectureEGeometry.Incidence
open ZeroCycles Chow PrincipalOrders
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Ideal.Quotient.field
variable {k : Type u} [Field k] [CharZero k] {I U X : Scheme.{u}}

private theorem curve_nonconstant (C : Curve.{u}) (g : C.scheme ⟶ X) [LocallyQuasiFinite g] :
    ¬ (range g).Subsingleton := by
  intro hc
  let y := g (genericPoint C.scheme)
  have he : g ⁻¹' ({y} : Set X) = univ := eq_univ_of_forall (fun x =>
    hc (mem_range_self x) (mem_range_self (genericPoint C.scheme)))
  have h := g.isDiscrete_preimage_singleton y
  rw [he] at h
  haveI : DiscreteTopology C.scheme := isDiscrete_univ_iff.mp h
  have hd := topologicalKrullDim_zero_of_discreteTopology C.scheme
  rw [C.dimension] at hd
  norm_num at hd

/-- Finite pushforward on varieties in characteristic zero preserves every
principal relation, even on singular source and target. -/
theorem finite_pushRespects [IsNoetherian X] (q : I ⟶ X) [IsFinite q]
    (r : X ⟶ Spec (.of k)) [LocallyOfFiniteType r] : WeilEvaluation.PushRespects q := by
  unfold WeilEvaluation.PushRespects rationalEquivalence
  rw [AddSubgroup.closure_le]
  rintro _ ⟨E, a, rfl⟩
  let g := E.inclusion ≫ q
  let hn := curve_nonconstant E.curve g
  let D := ChowCurveImage.embeddedImage E.curve g hn
  haveI hf : IsFinite g.toImage := (ChowCurveImage.finite_surjective_to_curve_image E.curve g hn).1
  haveI hs : Surjective g.toImage := (ChowCurveImage.finite_surjective_to_curve_image E.curve g hn).2
  obtain ⟨b,hb⟩ : ∃ b : D.curve.scheme.functionFieldˣ, pushforward g.toImage (principalDivisor E.curve a) =
      principalDivisor D.curve b := ⟨_, @ChowFiniteOrder.finite_curve_push_principal E.curve D.curve g.toImage hf hs k _ _ (D.inclusion ≫ r) _ a⟩
  have eq := DFunLike.congr_fun (pushforward_comp g.toImage g.imageι) (principalDivisor E.curve a)
  change pushforward (g.toImage ≫ g.imageι) _ = pushforward D.inclusion (pushforward g.toImage _) at eq
  have dep {A B : Scheme.{u}} (v w : A ⟶ B) [IsProper v] [IsProper w] (e : v = w) :
      pushforward v = pushforward w := by cases e; rfl
  rw [dep _ _ g.toImage_imageι] at eq
  change pushforward q (pushforward E.inclusion (principalDivisor E.curve a)) ∈ rationalEquivalence X
  rw [← AddMonoidHom.comp_apply, ← pushforward_comp, eq.trans (congrArg (pushforward D.inclusion) hb)]
  exact AddSubgroup.subset_closure ⟨D,b,rfl⟩

end
end ConjectureEGeometry.Incidence
