import ConjectureE.GeometricCohomology.CompareSurjection
import ConjectureE.GeometricCohomology.CompareComponents
import ConjectureE.GeometricCohomology.CompareDensity

/-! # Density at a rational point over a complex subfield -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal EtaleScheme SheafLift
variable {k ι : Type} [Field k] {X V T U Y Z : Scheme.{0}}
    {p : X ⟶ space k} {s : T ⟶ space k} {π : ι → (T ⟶ X)}
    {t : space k ⟶ T} {x : space k ⟶ X}

open GeometricCohomology.Jet.Analytification GeometricCohomology.Jet.Analytification.Comparison
open ComplexPoints AuxiliaryTopology Hypersurface

open EtaleScheme.Comparison
variable {q : V ⟶ Spec CField} {z : Pt q} {i : V ⟶ T}
  [IsAlgClosed k] (e : k →+* ℂ) (he : spec e ≫ t = morphism z ≫ i) [Smooth q]

/-- Comparison with the étale group on the original scheme. -/
def compare : FundamentalGroup (Pt q) z →* Fundamental t :=
  (EtaleScheme.Comparison.descend e he).comp (geometric i rfl)

theorem compare_transitive (d : IsPullback i q s (spec e)) (C : Cover T)
    [AlgebraicGeometry.IsIntegral C.X] (a b : Points C t) :
    ∃ γ, onFibre C (compare e he γ) a = b := by
  let D := C.over i
  haveI : AlgebraicGeometry.IsIntegral D.X :=
    integral_over ((IsPullback.of_hasPullback C.p i).paste_vert d)
  let u := transport (scalar e he) C
  let v : Points D (morphism z) ≃ Points C (morphism z ≫ i) := C.project i rfl
  obtain ⟨γ,hγ⟩ := along_transitive D (v.symm (u a)) (v.symm (u b))
  let g := FundamentalGroup.fromPath (.mk γ)
  have hg : onFibre D (toEtale z g) (v.symm (u a)) = v.symm (u b) := hγ
  refine ⟨g,u.injective ?_⟩
  apply (descend_apply e he C (pushFundamental i rfl (toEtale z g)) a).trans
  change onFibre C (pushFundamental i rfl (toEtale z g)) (u a) = u b
  have hv := action_project i rfl (toEtale z g) C (v.symm (u a))
  change onFibre C (pushFundamental i rfl (toEtale z g)) (v (v.symm (u a))) =
    v (onFibre D (toEtale z g) (v.symm (u a))) at hv
  rwa [v.apply_symm_apply,hg,v.apply_symm_apply] at hv

theorem compare_dense [Smooth s] (d : IsPullback i q s (spec e)) :
    DenseRange (compare e he) := by
  intro g
  apply mem_closure_iff.mpr
  intro W hW hg
  have ho : IsOpen ((fun h => g * h) ⁻¹' W) := hW.preimage (continuous_const_mul g)
  have h1 : 1 ∈ (fun h => g * h) ⁻¹' W := by simpa using hg
  obtain ⟨C,a,hi,hC⟩ := detect s ho h1
  obtain ⟨γ,hγ⟩ := compare_transitive e he d C a (onFibre C g a)
  have h : onFibre C (g⁻¹ * compare e he γ) a = a := by
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,hγ]
    exact (onFibre C g).symm_apply_apply _
  have hw : g * (g⁻¹ * compare e he γ) ∈ W := hC _ h
  rw [mul_inv_cancel_left] at hw
  exact ⟨_,hw,γ,rfl⟩

theorem compare_natural {r : U ⟶ Spec CField} [Smooth r] {w : Pt r} {j : U ⟶ X}
    (hw : spec e ≫ x = morphism w ≫ j)
    (a : V ⟶ U) (ha : a ≫ r = q) (hz : change a ha z = w)
    (f : T ⟶ X) (hf : t ≫ f = x) (hc : i ≫ f = a ≫ j)
    (g : FundamentalGroup (Pt q) z) :
    pushFundamental f hf (compare e he g) =
      compare e hw (FundamentalGroup.mapOfEq (change a ha) hz g) := by
  subst w
  have H : (morphism z ≫ i) ≫ f = morphism (change a ha z) ≫ j := by
    rw [Category.assoc,hc,← Category.assoc,change_eq a ha z]
  have H' : morphism z ≫ i ≫ f = morphism (change a ha z) ≫ j :=
    (Category.assoc ..).symm.trans H
  have hm : FundamentalGroup.mapOfEq (change a ha) (rfl : change a ha z = _) g =
      FundamentalGroup.map (change a ha) z g := by
    obtain ⟨γ,hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
    rw [← show FundamentalGroup.fromPath (.mk γ) = g from hγ,FundamentalGroup.mapOfEq_apply]
    rfl
  rw [hm]
  change pushFundamental f hf (EtaleScheme.Comparison.descend e he
    (pushFundamental i rfl (toEtale z g))) =
    EtaleScheme.Comparison.descend e hw (pushFundamental j rfl
      (toEtale (change a ha z) (FundamentalGroup.map (change a ha) z g)))
  rw [← descend_push f hf H e hw he,GeometricCohomology.Jet.Analytification.Comparison.natural,push_paste _ _ _ _ _ H' rfl,
    push_paste j a _ _ _ H' hc.symm]

end
end ConjectureE.BrauerGeometry.Ordered
