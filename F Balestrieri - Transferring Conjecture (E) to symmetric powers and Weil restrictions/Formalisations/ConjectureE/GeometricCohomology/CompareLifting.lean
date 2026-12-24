import ConjectureE.GeometricCohomology.Jets.EtaleCovering

/-! # Analytic path lifting in the geometric fibres of finite étale schemes -/

namespace ConjectureE.GeometricCohomology.Jet.Analytification.Comparison
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open EtaleScheme
open scoped unitInterval

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

variable {U V : Scheme.{0}} {u : U ⟶ Spec CField} {v : V ⟶ Spec CField}
    {x y z : Pt u}

abbrev projection (u : U ⟶ Spec CField) (C : Cover U) : C(Pt (C.p ≫ u), Pt u) :=
  pointsAtMap C.p u (RingHom.id ℂ)

def fibre (C : Cover U) (x : Pt u) :
    Points C (morphism x) ≃ (projection u C ⁻¹' {x}) where
  toFun z := ⟨⟨z.val,by change z.val ≫ C.p ≫ u = _; rw [← Category.assoc,z.property]; exact x.property⟩,
    Subtype.ext z.property⟩
  invFun z := ⟨morphism z.val,congrArg morphism (show projection u C z.val = x from z.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Smooth u]

theorem covering (u : U ⟶ Spec CField) [Smooth u] (C : Cover U) :
    IsCoveringMap (projection u C) := Covering.finite_etale C.p u

/-- Transport the actual algebraic lifts of a complex point by analytic
continuation in a finite étale cover. -/
def along (γ : Path.Homotopic.Quotient x y) (C : Cover U) :
    Points C (morphism x) ≃ Points C (morphism y) :=
  ((fibre C x).trans (Equiv.ofBijective ((covering u C).monodromy γ)
    ((covering u C).monodromy_bijective γ))).trans (fibre C y).symm

theorem along_apply (γ : Path.Homotopic.Quotient x y) (C : Cover U)
    (a : Points C (morphism x)) :
    fibre C y (along γ C a) = (covering u C).monodromy γ (fibre C x a) :=
  (fibre C y).apply_symm_apply _

theorem along_refl (x : Pt u) (C : Cover U) (a : Points C (morphism x)) :
    along (.refl x) C a = a := by
  apply (fibre C x).injective
  rw [along_apply,IsCoveringMap.monodromy_refl]
  rfl

theorem along_trans (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) (C : Cover U) (a : Points C (morphism x)) :
    along (γ.trans δ) C a = along δ C (along γ C a) := by
  apply (fibre C z).injective
  rw [along_apply,along_apply,along_apply,IsCoveringMap.monodromy_trans_apply]

theorem along_iff (γ : Path x y) (C : Cover U)
    (a : Points C (morphism x)) (b : Points C (morphism y)) :
    along (.mk γ) C a = b ↔
      ∃ L : I → Pt (C.p ≫ u), Continuous L ∧ projection u C ∘ L = γ ∧
        morphism (L 0) = a.val ∧ morphism (L 1) = b.val := by
  let e := fibre C x a
  have he : γ 0 = projection u C e.val := γ.source.trans e.property.symm
  let L := (covering u C).liftPath γ e.val he
  have ht : along (.mk γ) C a = b ↔ L 1 = (fibre C y b).val := by
    rw [← (fibre C y).injective.eq_iff,along_apply]
    exact Subtype.ext_iff
  rw [ht]
  constructor
  · intro h
    exact ⟨L,L.continuous,(covering u C).liftPath_lifts ..,
      congrArg morphism ((covering u C).liftPath_zero ..),congrArg morphism h⟩
  rintro ⟨s,hs,hp,h₀,h₁⟩
  have h : s = ⇑L := ((covering u C).eq_liftPath_iff he).mpr ⟨hs,hp,Subtype.ext h₀⟩
  exact (congrFun h 1).symm.trans (Subtype.ext h₁)

theorem along_natural (γ : Path.Homotopic.Quotient x y) {C D : Cover U} (f : C ⟶ D)
    (a : Points C (morphism x)) :
    along γ D (mapPoint f a) = mapPoint f (along γ C a) := by
  obtain ⟨γ⟩ := γ
  obtain ⟨L,hL,hp,h₀,h₁⟩ := (along_iff γ C a _).mp rfl
  have he : f.val ≫ D.p ≫ u = C.p ≫ u := by rw [← Category.assoc,f.property]
  apply (along_iff γ D _ _).mpr
  refine ⟨overMap f.val he ∘ L,(overMap_continuous f.val he).comp hL,?_,?_,?_⟩
  · funext t
    rw [← show projection u C (L t) = γ t from congrFun hp t]
    exact Subtype.ext (show (morphism (L t) ≫ f.val) ≫ D.p = morphism (L t) ≫ C.p by
      rw [Category.assoc,f.property])
  · exact congrArg (fun z => z ≫ f.val) h₀
  exact congrArg (fun z => z ≫ f.val) h₁

end
end ConjectureE.GeometricCohomology.Jet.Analytification.Comparison
