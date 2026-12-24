import ConjectureE.SheafLift.PatchOverlap

/-! # Integral charts through the missing rational points -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal NormalOpen
open scoped TensorProduct nonZeroDivisors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R A B K k : Type} [CommRing R] [CommRing A] [CommRing B]
    [Field k] [Field K] [Algebra R A] [Algebra.Etale R A] [Algebra R B] [Algebra.Etale R B]

theorem pointed_domain (π : space R ⟶ space k) [Smooth π] (β : B →+* K) :
    ∃ (D : CommRingCat.{0}) (_ : IsDomain D) (_ : Algebra R D) (_ : Algebra.Etale R D)
      (g : B →ₐ[R] D) (γ : D →+* K), γ.comp g.toRingHom = β := by
  let f := spec (algebraMap R B) ≫ π
  haveI := etale_spec R B
  haveI : Smooth f := inferInstanceAs (Smooth (spec (algebraMap R B) ≫ π))
  haveI : QuasiCompact f := inferInstanceAs (QuasiCompact (spec (algebraMap R B) ≫ π))
  obtain ⟨W,hw,_,_⟩ := EtaleScheme.integral_neighbourhood f (spec β)
  let Y := W.toScheme
  haveI : IsAffine Y := isAffine_of_isAffineHom W.ι
  let D := Γ(Y,⊤)
  let e := Y.isoSpec
  haveI : AlgebraicGeometry.IsIntegral (Spec D) := isIntegral_of_isOpenImmersion e.inv
  have hd := (affine_isIntegral_iff D).mp inferInstance
  obtain ⟨a,et,j,hj⟩ := present (U := test R B) (e.inv ≫ W.ι)
  obtain ⟨g,rfl⟩ := arrow_surjective j
  let v := IsOpenImmersion.lift W.ι (spec β) hw ≫ e.hom
  let γ := (Spec.preimage v).hom
  refine ⟨D,hd,a,et,g,γ,?_⟩
  have hv : spec γ = v := Spec.map_preimage _
  have he : spec g.toRingHom = e.inv ≫ W.ι := hj
  have hh : spec (γ.comp g.toRingHom) = spec β := by
    rw [← spec_comp,he,hv]
    unfold v
    rw [Category.assoc,Iso.hom_inv_id_assoc,IsOpenImmersion.lift_fac]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)

theorem pointed_pair (π : space R ⟶ space k) [Smooth π]
    (ε : A →+* K) (z : B →+* K) (hz : z.comp (algebraMap R B) = ε.comp (algebraMap R A)) :
    ∃ (D : CommRingCat.{0}) (_ : IsDomain D) (_ : Algebra R D) (_ : Algebra.Etale R D)
      (g : A →ₐ[R] D) (_ : B →ₐ[R] D) (γ : D →+* K), γ.comp g.toRingHom = ε := by
  letI : Algebra R K := (ε.comp (algebraMap R A)).toAlgebra
  let l : A →ₐ[R] K := ⟨ε,fun _ => rfl⟩
  let m : B →ₐ[R] K := ⟨z,DFunLike.congr_fun hz⟩
  let T := A ⊗[R] B
  let u : A →ₐ[R] T := Algebra.TensorProduct.includeLeft
  let v : B →ₐ[R] T := Algebra.TensorProduct.includeRight
  let β : T →ₐ[R] K := Algebra.TensorProduct.lift l m (fun _ _ => Commute.all _ _)
  haveI : Algebra.Etale R T := Algebra.Etale.comp R A (A ⊗[R] B)
  obtain ⟨D,d,a,e,q,γ,hγ⟩ := pointed_domain π β.toRingHom
  refine ⟨D,d,a,e,q.comp u,q.comp v,γ,?_⟩
  ext x
  change γ (q (u x)) = ε x
  rw [show γ (q (u x)) = β (u x) from DFunLike.congr_fun hγ (u x)]
  change β (x ⊗ₜ[R] (1 : B)) = l x
  change l x * m 1 = l x
  rw [map_one,mul_one]

variable [IsDomain R] [Ring.DimensionLEOne R] [IsNoetherianRing R]

theorem glue_with_points (π : space R ⟶ space k) [Smooth π]
    {a : integers (space R) ⟶ two (gm R)} {s : R} (hs : s ≠ 0)
    (openLift : Lifts (gm R) (value a (test R (Localization.Away (algebraMap R A s)))))
    (coverLift : Lifts (gm R) (value a (test R B)))
    (points : ∀ p : PrimeSpectrum A, algebraMap R A s ∈ p.asIdeal →
      ∃ (ε : A →+* K) (z : B →+* K), Function.Surjective ε ∧ RingHom.ker ε = p.asIdeal ∧
        z.comp (algebraMap R B) = ε.comp (algebraMap R A)) :
    Lifts (gm R) (value a (test R A)) := by
  obtain ⟨x,hx⟩ := openLift
  apply glue_curve (K := K) π x hx
  intro p hp
  obtain ⟨ε,z,he,hk,hz⟩ := points p hp
  obtain ⟨D,d,t,e,g,h,γ,hγ⟩ := pointed_pair π ε z hz
  have hi : Function.Injective (algebraMap R D) :=
    Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance
  refine ⟨D,d,t,e,g,γ,hγ.symm ▸ he,by rw [hγ,hk],?_,?_⟩
  · rw [g.commutes]
    exact (map_ne_zero_iff _ hi).mpr hs
  · simpa only [res_value] using coverLift.restrict (arrow h)

end
end ConjectureE.SheafLift
