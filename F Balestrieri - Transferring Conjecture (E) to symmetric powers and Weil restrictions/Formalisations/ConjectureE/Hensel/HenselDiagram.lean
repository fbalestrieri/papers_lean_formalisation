import ConjectureE.Hensel.HenselPoints

/-! # Simultaneous lifting of conjugate points on the two étale covers -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hensel
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y : Scheme.{0}} {R F : Type} [CommRing R] [Field F]

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

/-- The two conjugate points of the first test lift along the
difference cover because both reduce to points defined over Ω. -/
theorem diagram [HenselianLocalRing R] (D : CyclicDiagram X)
    (π : R →+* F) (hp : Function.Surjective π) (σ : R →+* R)
    (j : Ω →+* F) (g : Ω →+* Ω) (τ : F →+* F)
    (e : π.comp σ = τ.comp π) (e' : τ.comp j = j.comp g)
    (p : space R ⟶ X) (fix : spec σ ≫ p = p)
    (x : space Ω ⟶ X) (fx : spec g ≫ x = x) (ex : spec j ≫ x = spec π ≫ p) :
    ∃ (y : space R ⟶ D.T) (z : space R ⟶ D.V),
      y ≫ D.f = p ∧ z ≫ D.e ≫ pullback.fst D.f D.f = y ∧
        z ≫ D.e ≫ pullback.snd D.f D.f = spec σ ≫ y := by
  obtain ⟨y₀,h₀⟩ := geometric_lift D.f x
  obtain ⟨y,hy,ey⟩ := lift π hp D.f p (spec j ≫ y₀) (by rw [Category.assoc,h₀,ex])
  let a := pullback.lift y (spec σ ≫ y)
    (show y ≫ D.f = (spec σ ≫ y) ≫ D.f by rw [Category.assoc,hy,fix])
  let b := pullback.lift y₀ (spec g ≫ y₀)
    (show y₀ ≫ D.f = (spec g ≫ y₀) ≫ D.f by rw [Category.assoc,h₀,fx])
  have eq : spec j ≫ b = spec π ≫ a := by
    apply pullback.hom_ext
    · simp only [a,b,Category.assoc,pullback.lift_fst,ey]
    simp only [a,b,Category.assoc,pullback.lift_snd]
    rw [spec_comp_assoc,spec_comp_assoc,e,← e',← spec_comp_assoc π τ,ey,spec_comp_assoc]
  obtain ⟨z₀,hz₀⟩ := geometric_lift D.e b
  obtain ⟨z,hz,_⟩ := lift π hp D.e a (spec j ≫ z₀) (by rw [Category.assoc,hz₀,eq])
  exact ⟨y,z,hy,by rw [← Category.assoc,hz,pullback.lift_fst],
    by rw [← Category.assoc,hz,pullback.lift_snd]⟩

/-- It suffices that the larger residue field contain an algebraic
closure of the smaller one. Its image is stable by normality. -/
theorem integral_pair {A G : Type} [CommRing A] [Field G] [Algebra F G]
    [HenselianLocalRing R] (D : CyclicDiagram X)
    (j : A →+* R) (a : A →+* F) (π : R →+* G) (hp : Function.Surjective π)
    (red : π.comp j = (algebraMap F G).comp a)
    (σ : R →+* R) (fixed : σ.comp j = j)
    (τ : G →ₐ[F] G) (e : π.comp σ = τ.toRingHom.comp π)
    (c : AlgebraicClosure F →ₐ[F] G) (p : space A ⟶ X) :
    ∃ (y : space R ⟶ D.T) (z : space R ⟶ D.V),
      y ≫ D.f = spec j ≫ p ∧ z ≫ D.e ≫ pullback.fst D.f D.f = y ∧
        z ≫ D.e ≫ pullback.snd D.f D.f = spec σ ≫ y := by
  obtain ⟨g,hg⟩ := normal_embeddings c (τ.comp c)
  let d := algebraMap F (AlgebraicClosure F)
  refine diagram D π hp σ c.toRingHom g.toAlgHom.toRingHom τ.toRingHom e
    (RingHom.ext fun x => (hg x).symm) (spec j ≫ p) ?_ (spec d ≫ spec a ≫ p) ?_ ?_
  · rw [spec_comp_assoc,fixed]
  · rw [spec_comp_assoc,show g.toAlgHom.toRingHom.comp d = d from g.toAlgHom.comp_algebraMap]
  · rw [spec_comp_assoc,spec_comp_assoc,spec_comp_assoc,red,
      show c.toRingHom.comp d = algebraMap F G from c.comp_algebraMap]

end
end ConjectureE.Hensel
