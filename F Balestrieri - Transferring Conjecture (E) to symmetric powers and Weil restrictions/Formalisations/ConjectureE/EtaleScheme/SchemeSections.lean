import ConjectureE.EtaleScheme.SchemeFundamental

/-! # Rational sections and transport of paths on schemes -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureE.EtaleScheme
open Infinitesimal Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {U : Scheme.{0}} {Ω E A : Type} [Field Ω] [Field E] [CommRing A]

variable {η : Spec (.of Ω) ⟶ U}

variable [Algebra A Ω] [Algebra A E]

/-- Pull a path on an affine chart through the functor restricting
finite étale covers of the scheme to that chart. -/
def pathFromChart (j : Spec (.of A) ⟶ U) (h : spec (algebraMap A Ω) ≫ j = η)
    {θ : Spec (.of E) ⟶ U} (h' : spec (algebraMap A E) ≫ j = θ)
    (T : EtaleFibre.Path A Ω E) : fibreFunctor η ≅ fibreFunctor θ := by
  let e (C : Cover U) := (C.pointEquiv j h).symm.trans
    ((T.transport (C.model j)).trans (C.pointEquiv j h'))
  have he (C : Cover U) (x : EtaleFibre.Points (C.model j) Ω) :
      e C (C.pointEquiv j h x) = C.pointEquiv j h' (T.transport (C.model j) x) := by
    simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
  refine NatIso.ofComponents (fun C => FintypeCat.equivEquivIso (e C)) ?_
  intro C D f
  apply FintypeCat.hom_ext
  intro x
  change e D (mapPoint f x) = mapPoint f (e C x)
  obtain ⟨b,hb⟩ := affine_arrow j f
  obtain ⟨y,rfl⟩ := (C.pointEquiv j h).surjective x
  rw [← hb Ω η h,he,he,T.naturality,hb]

end
end ConjectureE.EtaleScheme
