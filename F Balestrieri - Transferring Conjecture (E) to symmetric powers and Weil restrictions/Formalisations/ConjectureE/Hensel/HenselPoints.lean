import ConjectureE.Hensel.HenselEtale
import ConjectureE.SheafLift.CyclicEvaluation

/-! # Lifting étale points with prescribed reduction -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hensel
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y : Scheme.{0}} {R F : Type} [CommRing R] [Field F]

theorem lift_section [HenselianLocalRing R] (π : R →+* F) (hp : Function.Surjective π)
    (q : Y ⟶ space R) [Etale q] (x : space F ⟶ Y) (hx : x ≫ q = spec π) :
    ∃ y : space R ⟶ Y, y ≫ q = 𝟙 _ ∧ spec π ≫ y = x := by
  let e := IsLocalRing.closedPoint F
  obtain ⟨A,i,hi,he,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x e ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨a,ha⟩ := factor_spec i x (by
    rintro _ ⟨z,rfl⟩
    rwa [Subsingleton.elim z e])
  let g := (Spec.preimage (i ≫ q)).hom
  have eg : spec g = i ≫ q := Spec.map_preimage _
  have hg : g.Etale := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom g)).mp
    change Etale (spec g)
    rw [eg]
    infer_instance
  have ea : a.comp g = π := by
    have H : spec (a.comp g) = spec π := by
      rw [← spec_comp,eg,← Category.assoc,ha,hx]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective H)
  obtain ⟨b,hb,eb⟩ := etale π hp g hg a ea
  refine ⟨spec b ≫ i,?_,?_⟩
  · rw [Category.assoc,← eg,spec_comp,hb]
    exact Spec.map_id _
  rw [← Category.assoc,spec_comp,eb,ha]

theorem lift [HenselianLocalRing R] (π : R →+* F) (hp : Function.Surjective π)
    (q : Y ⟶ X) [Etale q] (z : space R ⟶ X) (x : space F ⟶ Y)
    (hx : x ≫ q = spec π ≫ z) :
    ∃ y : space R ⟶ Y, y ≫ q = z ∧ spec π ≫ y = x := by
  obtain ⟨y,hy,ey⟩ := lift_section π hp (pullback.snd q z)
    (pullback.lift x (spec π) hx) (pullback.lift_snd _ _ _)
  refine ⟨y ≫ pullback.fst q z,?_,?_⟩
  · rw [Category.assoc,pullback.condition,← Category.assoc,hy,Category.id_comp]
  rw [← Category.assoc,ey,pullback.lift_fst]

theorem geometric_section [IsAlgClosed F] (q : Y ⟶ space F) [Etale q] [Nonempty Y] :
    ∃ y : space F ⟶ Y, y ≫ q = 𝟙 _ := by
  obtain ⟨A,i,hi,⟨a,_⟩,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show Classical.arbitrary Y ∈ (⊤ : Y.Opens) from trivial)
  let g := (Spec.preimage (i ≫ q)).hom
  have eg : spec g = i ≫ q := Spec.map_preimage _
  letI := g.toAlgebra
  haveI : Algebra.Etale F A := by
    apply RingHom.etale_algebraMap.mp
    apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom g)).mp
    change Etale (spec g)
    rw [eg]
    infer_instance
  haveI : Module.Finite F A := Module.Finite.of_quasiFinite
  let P := a.asIdeal
  haveI : P.IsPrime := a.isPrime
  let u : A ⧸ P →ₐ[F] F := IsAlgClosed.lift
  let v := u.comp (Ideal.Quotient.mkₐ F P)
  refine ⟨spec v.toRingHom ≫ i,?_⟩
  rw [Category.assoc,← eg,spec_comp,show v.toRingHom.comp g = RingHom.id F from v.comp_algebraMap]
  exact Spec.map_id _

theorem geometric_lift [IsAlgClosed F] (q : Y ⟶ X) [Etale q] [Surjective q]
    (x : space F ⟶ X) : ∃ y : space F ⟶ Y, y ≫ q = x := by
  haveI : Nonempty ↥(pullback q x : Scheme.{0}) := by
    obtain ⟨y,_⟩ := (pullback.snd q x).surjective (IsLocalRing.closedPoint F)
    exact ⟨y⟩
  obtain ⟨y,hy⟩ := geometric_section (pullback.snd q x)
  exact ⟨y ≫ pullback.fst q x,by
    rw [Category.assoc,pullback.condition,← Category.assoc,hy,Category.id_comp]⟩

end
end ConjectureE.Hensel
