import ConjectureE.BrauerGeometry.WeightAbove
import ConjectureE.BrauerGeometry.WeightCharts

/-! # Local comparison of two twisted probes after base change -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight
open SheafLift SheafLift.RootTrace Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n : ℕ}
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

variable {C D E F : Chart f z} {T V W : Y.Etale}
namespace Refine

theorem lift_pair (a b : Point z ⊤) (p : Z ⟶ X) [Etale p]
    (i : Z ⟶ space a.R) (j : Z ⟶ space b.R)
    (hi : i ≫ a.P.map = p) (hj : j ≫ b.P.map = p) (x : Z) :
    ∃ (c : Point z ⊤) (s : space c.R ⟶ Z) (_ : Etale s) (g : Arrow a c) (h : Arrow b c),
      s ≫ p = c.P.map ∧ s ≫ i = spec g.hom ∧ s ≫ j = spec h.hom ∧ x ∈ Set.range s := by
  obtain ⟨R,t,ht,w,hw⟩ := Scheme.exists_Spec_apply_eq x
  let U : Probe X := ⟨R,t ≫ p⟩
  let r : a.R →+* U.R := (Spec.preimage (t ≫ i)).hom
  let u : b.R →+* U.R := (Spec.preimage (t ≫ j)).hom
  have hr : spec r = t ≫ i := Spec.map_preimage _
  have hu : spec u = t ≫ j := Spec.map_preimage _
  let α : a.P.Map U := ⟨r,by rw [hr,Category.assoc,hi]⟩
  let β : b.P.Map U := ⟨u,by rw [hu,Category.assoc,hj]⟩
  obtain ⟨S,_,_,_,_,g,hg⟩ := Arrow.local_arrow a (b.along β) α
  let c := (b.along β).refine S
  haveI := etale_spec (b.along β).R S
  have ff := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
    (RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat (b.along β).R S))).2
  obtain ⟨v,hv⟩ := ff w
  refine ⟨c,spec (algebraMap (b.along β).R S) ≫ t,inferInstance,g,(Arrow.along b β).trans (Arrow.inc (b.along β) S),Category.assoc ..,?_,?_,v,
    (congrArg t hv).trans hw⟩
  · rw [Category.assoc,← hr,spec_comp]
    exact (congrArg (fun l => spec l.hom) hg).symm
  · rw [Category.assoc,← hu,spec_comp]
    rfl

theorem map_of_square {C D : Chart f z} (l : D.U.test ⟶ C.U.test) (g : Arrow C.a D.a)
    (e : l.left ≫ spec C.r = spec D.r ≫ spec g.hom) :
    ∃ v : Map C D, v.base.site = l ∧ v.twist = g := by
  obtain ⟨b,rfl⟩ := site_of l
  change spec b.hom ≫ _ = _ at e
  rw [spec_comp,spec_comp] at e
  have he : b.hom.comp C.r = D.r.comp g.hom :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  exact ⟨⟨b,g,he⟩,rfl,rfl⟩

end Refine

end
end ConjectureE.Gabber.Twist.Weight
