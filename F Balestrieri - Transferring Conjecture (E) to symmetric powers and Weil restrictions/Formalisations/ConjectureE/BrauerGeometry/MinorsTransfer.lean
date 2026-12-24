import ConjectureE.BrauerGeometry.MinorsGeneration

/-! # Generation and extension over affine opens -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.BrauerGeometry.Minors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

variable {R A S B : CommRingCat.{0}} {X Y Z : Scheme.{0}} {m : ℕ}

variable {C V : Scheme.{0}} {p : Y ⟶ X} {ρ : V ⟶ X} {q : C ⟶ V}
    {g : C ⟶ Y} {U : X.Opens} {T : V.Opens}

theorem pre (h : g ≫ p = q ≫ ρ) (ht : T ≤ ρ ⁻¹ᵁ U) :
    q ⁻¹ᵁ T ≤ g ⁻¹ᵁ p ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, h]
  exact q.preimage_mono ht

theorem app_comm (h : g ≫ p = q ≫ ρ) (ht : T ≤ ρ ⁻¹ᵁ U) :
    p.app U ≫ g.appLE _ _ (pre h ht) = ρ.appLE U T ht ≫ q.app T := by
  rw [← Scheme.Hom.comp_appLE, q.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  congr 1

theorem span_app [IsFinite p] [IsFinite q] (h : g ≫ p = q ≫ ρ)
    [IsClosedImmersion (pullback.lift g q h)] (ht : T ≤ ρ ⁻¹ᵁ U)
    (hU : IsAffineOpen U) (hT : IsAffineOpen T) :
    letI := (q.app T).hom.toAlgebra
    Submodule.span Γ(V,T) (Set.range (g.appLE _ _ (pre h ht)).hom) = ⊤ := by
  have H := congrArg Spec.map (app_comm h ht)
  rw [Spec.map_comp,Spec.map_comp] at H
  haveI := closed_slice h H (SpreadCover.open_chart p U hU).flip
    (SpreadCover.open_chart q T hT).flip
    (IsAffineOpen.SpecMap_appLE_fromSpec _ hU hT ht)
    (IsAffineOpen.SpecMap_appLE_fromSpec _ (hU.preimage p) (hT.preimage q) (pre h ht))
  exact span_of_closed H

theorem based_of_chart {L E : CommRingCat.{0}} (p : R ⟶ A) (q : S ⟶ B) (s : L ⟶ E)
    (i : R ⟶ S) (u : A ⟶ B) (j : S ⟶ L) (z : B ⟶ E) (he : q ≫ z = j ≫ s)
    (po : IsPushout p (i ≫ j) (u ≫ z) s) (hj : Function.Injective j.hom)
    (hz : Function.Injective z.hom) (basis : Based s m)
    (span : letI := q.hom.toAlgebra; Submodule.span S (Set.range u.hom) = ⊤)
    (gen : letI := p.hom.toAlgebra
           ∃ (v : Fin m → A) (l : Fin m → A →ₗ[R] R), IsUnit ((i ≫ j).hom (pairing v l).det) ∧
             (ideal p m).map i.hom ≤ Ideal.span {i.hom (pairing v l).det}) :
    Based q m := by
  letI := p.hom.toAlgebra
  letI := q.hom.toAlgebra
  letI := s.hom.toAlgebra
  letI := (i ≫ j).hom.toAlgebra
  letI := (u ≫ z).hom.toAlgebra
  letI := (p ≫ u ≫ z).hom.toAlgebra
  haveI : IsScalarTower R A E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R L E := IsScalarTower.of_algebraMap_eq fun r =>
    ConcreteCategory.congr_hom po.w r
  haveI : Algebra.IsPushout R L A E := CommRingCat.isPushout_iff_isPushout.mp po.flip
  have H := Algebra.IsPushout.out (R := R) (S := L) (R' := A) (S' := E)
  obtain ⟨e⟩ := basis
  obtain ⟨v,l,unit,le⟩ := gen
  let Z : B →ₛₗ[j.hom] E := {
    toFun := z.hom
    map_add' := map_add z.hom
    map_smul' := fun a b => by
      change z.hom (q.hom a * b) = s.hom (j.hom a) * z.hom b
      rw [map_mul, show z.hom (q.hom a) = s.hom (j.hom a) from ConcreteCategory.congr_hom he a] }
  have H' (a : Fin m) (x : A) :
      H.lift ((Algebra.linearMap R L).comp (l a)) (Z (u.hom x)) = j.hom (i.hom (l a x)) :=
    H.lift_eq _ x
  exact free (i := i.hom) v l u.hom Z _ H' e hj hz unit le span

end
end ConjectureE.BrauerGeometry.Minors
