import ConjectureE.SheafLift.AffineTests
import ConjectureE.SheafLift.SectionDescent

/-! # Lifting and descent on the affine part of the small étale site -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra.Etale R A] [Algebra R B] [Algebra.Etale R B]
    {F F' : Ab (space R)}

theorem present {U : (space R).Etale} {D : CommRingCat.{0}} (f : Spec D ⟶ U.left)
    [Etale f] : ∃ (_ : Algebra R D) (_ : Algebra.Etale R D) (i : test R D ⟶ U), i.left = f := by
  let g := Spec.preimage (f ≫ U.hom)
  letI : Algebra R D := g.hom.toAlgebra
  have he : spec (algebraMap R D) = f ≫ U.hom := Spec.map_preimage _
  haveI : Etale (spec (algebraMap R D)) := by rw [he]; infer_instance
  letI := RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom (algebraMap R D))).mp this)
  exact ⟨inferInstance,inferInstance,MorphismProperty.Over.homMk f he.symm,rfl⟩

theorem affine_at (U : (space R).Etale) (p : U.left) :
    ∃ (D : CommRingCat.{0}) (_ : Algebra R D) (_ : Algebra.Etale R D) (i : test R D ⟶ U),
      p ∈ Set.range i.left := by
  obtain ⟨D,f,_,t,ht⟩ := Scheme.exists_Spec_apply_eq p
  obtain ⟨a,e,i,hi⟩ := present (U := U) f
  exact ⟨D,a,e,i,t,by rw [hi]; exact ht⟩

theorem eq_affine {U : (space R).Etale} {x y : Sec F U}
    (h : ∀ (D : Type) [CommRing D] [Algebra R D] [Algebra.Etale R D]
      (i : test R D ⟶ U), res F i x = res F i y) : x = y := by
  apply eq_locally
  intro p
  obtain ⟨D,a,e,i,t,ht⟩ := affine_at U p
  exact ⟨_,i,t,ht,h D i⟩

theorem descend_affine (f : A →ₐ[R] B)
    (surj : Function.Surjective (PrimeSpectrum.comap f.toRingHom)) (s : Sec F (test R B))
    (h : ∀ (D : Type) [CommRing D] [Algebra R D] [Algebra.Etale R D]
      (a b : B →ₐ[R] D), a.comp f = b.comp f →
        res F (arrow a) s = res F (arrow b) s) :
    ∃ x : Sec F (test R A), res F (arrow f) x = s := by
  haveI : Surjective (arrow f).left := ⟨surj⟩
  apply descend
  intro V i j e
  apply eq_affine
  intro D _ _ _ l
  obtain ⟨a,ha⟩ := arrow_surjective (l ≫ i)
  obtain ⟨b,hb⟩ := arrow_surjective (l ≫ j)
  rw [res_comp,res_comp,← ha,← hb]
  exact h D a b (arrow_injective (by rw [← arrow_comp,← arrow_comp,ha,hb,
    Category.assoc,Category.assoc,e]))

abbrev incl (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :=
  IsScalarTower.toAlgHom R A B

theorem affine_lift (φ : F ⟶ F') [Epi φ] (z : Sec F' (test R A)) :
    ∃ (D : CommRingCat.{0}) (_ : Algebra R D) (_ : Algebra.Etale R D)
      (_ : Algebra A D) (_ : IsScalarTower R A D) (_ : Algebra.Etale A D)
      (_ : Module.FaithfullyFlat A D) (y : Sec F (test R D)),
      atTest φ _ y = res F' (arrow (incl R A D)) z := by
  haveI : CompactSpace (test R A).left := inferInstanceAs (CompactSpace (Spec (.of A)))
  obtain ⟨V,u,x,_,_,_,hx⟩ := sheafEpi_singleAffineCover φ (U := test R A) z
  let D := Γ(V.left, ⊤)
  obtain ⟨a,e,i,hi⟩ := present (U := V) V.left.isoSpec.inv
  obtain ⟨f,hf⟩ := arrow_surjective (i ≫ u)
  have he : spec f.toRingHom = V.left.isoSpec.inv ≫ u.left :=
    (congrArg (fun m => m.left) hf).trans (congrArg (fun m => m ≫ u.left) hi)
  letI : Algebra A D := f.toAlgebra
  haveI : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  haveI : Etale (spec (algebraMap A D)) := by change Etale (spec f.toRingHom); rw [he]; infer_instance
  letI : Algebra.Etale A D := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom (algebraMap A D))).mp this)
  haveI : Surjective (spec f.toRingHom) := by rw [he]; infer_instance
  haveI : Module.FaithfullyFlat A D :=
    RingHom.faithfullyFlat_algebraMap_iff.mp
      (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
        ⟨RingHom.flat_algebraMap_iff.mpr inferInstance,(spec f.toRingHom).surjective⟩)
  refine ⟨D,a,e,inferInstance,inferInstance,inferInstance,inferInstance,res F i x,?_⟩
  change atTest φ _ _ = res F' (arrow f) z
  rw [natural,hf,← res_comp]
  exact congrArg (res F' i) hx

end
end ConjectureE.SheafLift
