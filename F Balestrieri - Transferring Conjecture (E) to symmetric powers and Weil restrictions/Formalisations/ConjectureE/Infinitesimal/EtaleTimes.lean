import ConjectureE.Infinitesimal.SquareZeroTriples
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Factorisation through affine opens and local quasi-finiteness of étale morphisms -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.AddMonObj
namespace ConjectureE.Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] Over.cartesianMonoidalCategory

variable {U X : Scheme.{0}} {k : Type} [Field k] [CharZero k]

theorem factor_spec {R A : CommRingCat.{0}} (i : Spec R ⟶ X) [IsOpenImmersion i]
    (a : Spec A ⟶ X) (ha : Set.range a ⊆ Set.range i) :
    ∃ f : R →+* A, spec f ≫ i = a := by
  let g := IsOpenImmersion.lift i a ha
  refine ⟨(Spec.preimage g).hom,?_⟩
  change Spec.map (Spec.preimage g) ≫ i = a
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac i a ha

theorem etale_quasiFinite (f : X ⟶ U) [Etale f] : LocallyQuasiFinite f := by
  constructor
  intro V hV W hW e
  letI := (f.appLE V W e).hom.toAlgebra
  haveI := RingHom.etale_algebraMap.mp (Etale.etale_appLE f hV hW e)
  apply RingHom.quasiFinite_algebraMap.mpr
  infer_instance

end
end ConjectureE.Infinitesimal
