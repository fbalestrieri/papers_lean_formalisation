import ConjectureE.BrauerGeometry.TraceArcGroup

/-! # The étale extension of a common fixed field and fixed points of schemes -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

variable [Algebra k E]

theorem fixed_descent {τ υ : Gal(E/k)}
    (hs : τ * τ = 1) (ht : υ * υ = 1) (hc : Commute τ υ)
    (x : space E ⟶ X)
    (hx : spec τ.toAlgHom.toRingHom ≫ x = x) (hy : spec υ.toAlgHom.toRingHom ≫ x = x) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra F E) (_ : Algebra.Etale F E)
      (σ ρ : E →ₐ[F] E), (∀ a, σ a = τ a) ∧ (∀ a, ρ a = υ a) ∧
        ∃ y : space F ⟶ X, spec (algebraMap F E) ≫ y = x := by
  let G := Subgroup.closure ({τ,υ} : Set (Gal(E/k)))
  letI : Fintype G := (small_group hs ht hc).fintype
  let F := FixedPoints.subfield G E
  haveI : FiniteDimensional F E := inferInstanceAs (FiniteDimensional (FixedPoints.subfield G E) E)
  haveI : Algebra.IsSeparable F E := inferInstanceAs
    (Algebra.IsSeparable (FixedPoints.subfield G E) E)
  haveI : Algebra.Etale F E :=
    { formallyEtale := Algebra.FormallyEtale.of_isSeparable F E
      finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  let σ : E →ₐ[F] E := { τ.toAlgHom.toRingHom with
    commutes' := fun a => a.property (⟨τ,Subgroup.subset_closure (by simp)⟩ : G) }
  let ρ : E →ₐ[F] E := { υ.toAlgHom.toRingHom with
    commutes' := fun a => a.property (⟨υ,Subgroup.subset_closure (by simp)⟩ : G) }
  refine ⟨F,inferInstance,inferInstance,inferInstance,σ,ρ,fun _ => rfl,fun _ => rfl,?_⟩
  obtain ⟨B,i,hi,hu,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x (IsLocalRing.closedPoint E) ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨f,hf⟩ := factor_spec i x (by
    rintro _ ⟨a,rfl⟩
    rwa [Subsingleton.elim a (IsLocalRing.closedPoint E)])
  have he (g : Gal(E/k)) (h : spec g.toAlgHom.toRingHom ≫ x = x) (a : B) : g (f a) = f a := by
    have H : spec g.toAlgHom.toRingHom ≫ spec f = spec f := by
      rw [← cancel_mono i,Category.assoc,hf,h]
    rw [spec_comp] at H
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective H)) a
  have mem (a : B) : f a ∈ F := by
    rintro ⟨g,hg⟩
    change g (f a) = f a
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      rcases h with rfl | (rfl : g = υ)
      · exact he _ hx a
      exact he _ hy a
    | one => rfl
    | mul u v _ _ hu hv => exact (congrArg u hv).trans hu
    | inv u _ hu => exact u.injective ((u.apply_symm_apply _).trans hu.symm)
  let r := f.codRestrict F mem
  exact ⟨spec r ≫ i,by rw [← Category.assoc,spec_comp];exact hf⟩

end
end ConjectureE.BrauerGeometry.Trace
