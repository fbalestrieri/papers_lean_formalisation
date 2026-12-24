import ConjectureE.ComparisonTheory.ComparisonTopology

/-! # Finite algebraic maps on complex points and the analytic fibres -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ZeroCycles

namespace Transfer

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

theorem support_injective (p : X ⟶ Spec CField) : Function.Injective (support (p := p)) := by
  intro x y he
  obtain ⟨A,i,hi,a,ha⟩ := X.exists_Spec_apply_eq (support x)
  letI : Algebra ℂ A := (Spec.preimage (i ≫ p)).hom.toAlgebra
  have h : i ≫ p = sp (algebraMap ℂ A) := (Spec.map_preimage _).symm
  obtain ⟨u,rfl⟩ := point_morphism (A := A) i h x ⟨a,ha⟩
  obtain ⟨v,rfl⟩ := point_morphism (A := A) i h y ⟨a,ha.trans he⟩
  have hv : sp u.toRingHom (IsLocalRing.closedPoint ℂ) =
      sp v.toRingHom (IsLocalRing.closedPoint ℂ) := i.isOpenEmbedding.injective he
  apply congrArg (point i h)
  apply AlgHom.ext
  intro t
  let z := t - algebraMap ℂ A (u t)
  have hz : z ∈ (sp u.toRingHom (IsLocalRing.closedPoint ℂ)).asIdeal :=
    (Hypersurface.closed_preimage _ _).mpr (show u z = 0 by rw [show z = _ from rfl,
      map_sub,u.commutes,show algebraMap ℂ ℂ (u t) = u t from rfl,sub_self])
  rw [hv] at hz
  have H : v z = 0 := (Hypersurface.closed_preimage _ _).mp hz
  rw [show z = _ from rfl,map_sub,v.commutes] at H
  exact (sub_eq_zero.mp H).symm

theorem finite_fibre (f : Y ⟶ X) [IsFinite f] (p : X ⟶ Spec CField) (x : Pt p) :
    (pointsAtMap f p (RingHom.id ℂ) ⁻¹' {x}).Finite := by
  refine ((f.finite_preimage_singleton (support x)).preimage
    (support_injective (f ≫ p)).injOn).subset ?_
  intro y hy
  exact congrArg support (show pointsAtMap f p (RingHom.id ℂ) y = x from hy)

variable {A : Type} [CommRing A] [Algebra ℂ A]

theorem point_onto (i : Spec (.of A) ⟶ X) [IsIso i]
    (hi : i ≫ p = sp (algebraMap ℂ A)) : Function.Surjective (point i hi) :=
  fun x => point_morphism i hi x (i.surjective (support x))

theorem point_closed (i : Spec (.of A) ⟶ X) [IsIso i]
    (hi : i ≫ p = sp (algebraMap ℂ A)) : IsClosedMap (point i hi) := by
  intro s hs
  have he : point i hi '' s = (point i hi '' sᶜ)ᶜ := by
    have hb : Function.Bijective (point i hi) := ⟨(point_embedding i hi).injective,point_onto i hi⟩
    rw [Set.image_compl_eq hb,compl_compl]
  rw [he]
  exact ((point_embedding i hi).isOpenMap _ hs.isOpen_compl).isClosed_compl

end Transfer

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
