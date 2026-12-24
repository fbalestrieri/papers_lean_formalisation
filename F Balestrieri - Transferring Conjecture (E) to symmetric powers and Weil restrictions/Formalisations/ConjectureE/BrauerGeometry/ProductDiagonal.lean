import ConjectureE.BrauerGeometry.ProductDensity
import ConjectureE.BrauerGeometry.ProductLoops

/-! # Diagonal multiplication in the étale fundamental group -/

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

variable [IsAlgClosed k] (e : k →+* ℂ) (ht : t ≫ s = 𝟙 _)
    {q : V ⟶ Spec CField} {z : Pt q} {i : V ⟶ T}
    (d : IsPullback i q s (spec e)) (he : spec e ≫ t = morphism z ≫ i)

omit [IsAlgClosed k] in
theorem pt_ext (v w : Pt q) (h : morphism v ≫ i = morphism w ≫ i) (d : IsPullback i q s (spec e)) :
    v = w :=
  Subtype.ext (d.hom_ext h ((pt_over v).trans (pt_over w).symm))

include d he in
omit [IsAlgClosed k] in
theorem lifted (a : T ⟶ T) (ha : a ≫ s = s) (h : t ≫ a = t) :
    ∃ (f : V ⟶ V) (hf : f ≫ q = q), change f hf z = z ∧ i ≫ a = f ≫ i := by
  let f := d.lift (i ≫ a) q (show (i ≫ a) ≫ s = q ≫ spec e by rw [Category.assoc,ha,d.w])
  have hf : f ≫ q = q := d.lift_snd ..
  have H : f ≫ i = i ≫ a := d.lift_fst ..
  refine ⟨f,hf,?_,H.symm⟩
  apply pt_ext e _ _ _ d
  rw [← change_eq,Category.assoc,H,← Category.assoc,← he,Category.assoc,h]

include d he in
theorem diagonal_compare [Smooth s] [Smooth q]
    (a b c : T ⟶ T) (ha : a ≫ s = s) (hb : b ≫ s = s) (hc : c ≫ s = s)
    (ht₁ : t ≫ a = t) (ht₂ : t ≫ b = t) (ht₃ : t ≫ c = t)
    (β : C(Pt q × Pt q, Pt q))
    (h₁ : ∀ v, morphism (β (v,v)) ≫ i = morphism v ≫ i ≫ a)
    (h₂ : ∀ v, morphism (β (v,z)) ≫ i = morphism v ≫ i ≫ b)
    (h₃ : ∀ v, morphism (β (z,v)) ≫ i = morphism v ≫ i ≫ c)
    (g : Fundamental t) :
    pushFundamental a ht₁ g = pushFundamental b ht₂ g * pushFundamental c ht₃ g := by
  obtain ⟨A,hA,hzA,iA⟩ := lifted e d he a ha ht₁
  obtain ⟨B,hB,hzB,iB⟩ := lifted e d he b hb ht₂
  obtain ⟨C,hC,hzC,iC⟩ := lifted e d he c hc ht₃
  apply congrFun ((compare_dense e he d).equalizer (continuous_push a ht₁)
    ((continuous_push b ht₂).mul (continuous_push c ht₃)) _) g
  funext u
  simp only [Function.comp_apply,Pi.mul_apply,compare_natural e he he A hA hzA a ht₁ iA,
    compare_natural e he he B hB hzB b ht₂ iB,compare_natural e he he C hC hzC c ht₃ iC]
  rw [← map_mul]
  apply congrArg (compare e he)
  apply diagonal_loop β
  · intro v
    exact pt_ext e _ _ (by rw [← change_eq,Category.assoc,← iA,h₁]) d
  · intro v
    exact pt_ext e _ _ (by rw [← change_eq,Category.assoc,← iB,h₂]) d
  · intro v
    exact pt_ext e _ _ (by rw [← change_eq,Category.assoc,← iC,h₃]) d

include d in
omit [IsAlgClosed k] in
theorem pair_map (b : pullback q q ⟶ T) (hb : b ≫ s = productMap q q ≫ spec e) :
    ∃ β : C(Pt q × Pt q, Pt q),
      ∀ v w, morphism (β (v,w)) ≫ i = morphism (productPt q q (v,w)) ≫ b := by
  let f := d.lift b (productMap q q) hb
  have hf : f ≫ q = productMap q q := d.lift_snd ..
  refine ⟨(change f hf).comp ⟨productPt q q,product_continuous q q⟩,fun v w => ?_⟩
  change (morphism (productPt q q (v,w)) ≫ f) ≫ i = _
  rw [Category.assoc,show f ≫ i = b from d.lift_fst ..]

omit [IsAlgClosed k] in
theorem complex_point (ht : t ≫ s = 𝟙 _) :
    ∃ z : Pt (pullback.snd s (spec e)),
      spec e ≫ t = morphism z ≫ pullback.fst s (spec e) := by
  let f := pullback.lift (spec e ≫ t) (𝟙 (Spec CField)) (show (spec e ≫ t) ≫ s = 𝟙 (Spec CField) ≫ spec e by
    rw [Category.assoc,ht,Category.comp_id,Category.id_comp])
  have hf : f ≫ pullback.snd s (spec e) = sp (RingHom.id ℂ) := by
    rw [sp_id,pullback.lift_snd]
  exact ⟨⟨f,hf⟩,(pullback.lift_fst ..).symm⟩

end
end ConjectureE.BrauerGeometry.Ordered
