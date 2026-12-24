import ConjectureE.Ultra.PointAgreement

/-! # Specialising witnesses along an ultrafilter -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {ι k : Type} [Field k] (U : Ultrafilter ι)
    {K : ι → Type} [∀ i, Field (K i)] {X W T : Scheme.{0}} [IsAffine W]

theorem eventual_lift (p : W ⟶ space k) [LocallyOfFiniteType p]
    (j : ∀ i, k →+* K i) (x : ∀ i, space (K i) ⟶ W) (hx : ∀ i, x i ≫ p = spec (j i))
    (v : T ⟶ W) [LocallyOfFiniteType v] (z : space (Product U K) ⟶ T)
    (hz : z ≫ v = limitPoint U x) :
    ∀ᶠ i in U, ∃ t : space (K i) ⟶ T, t ≫ v = x i := by
  let e := IsLocalRing.closedPoint (Product U K)
  obtain ⟨A,u,hu,y,hy⟩ := Scheme.exists_Spec_apply_eq (z e)
  have he : Set.range z ⊆ Set.range u := by
    rintro _ ⟨a,rfl⟩
    exact ⟨y,hy.trans (congrArg z (Subsingleton.elim _ _))⟩
  let c := IsOpenImmersion.lift u z he
  let f := u ≫ v
  have hc : c ≫ f = limitPoint U x := by
    rw [show f = u ≫ v from rfl,← Category.assoc,IsOpenImmersion.lift_fac,hz]
  have hσ : map U (fun i => RingHom.id (K i)) = RingHom.id _ := by
    apply RingHom.ext
    intro w
    obtain ⟨a,rfl⟩ := onto U K w
    rfl
  have H := affine_pair U (f ≫ p) p p f f f rfl rfl rfl j x
    (fun i => RingHom.id (K i)) hx (fun i => rfl) c hc
    (by rw [hσ,show spec (RingHom.id (Product U K)) = 𝟙 _ from Spec.map_id _,Category.id_comp])
  filter_upwards [H] with i hi
  obtain ⟨t,ht,_⟩ := hi
  exact ⟨t ≫ u,(Category.assoc ..).trans ht⟩

theorem linked_specialize (p : X ⟶ space k) [IsProper p] {n : ℕ}
    (a b : W ⟶ X) [LocallyOfFiniteType (a ≫ p)] (e : a ≫ p = b ≫ p)
    (j : ∀ i, k →+* K i) (x : ∀ i, space (K i) ⟶ W) (hx : ∀ i, x i ≫ a ≫ p = spec (j i))
    (h : Linked p n (limitPoint U x ≫ a) (limitPoint U x ≫ b)) :
    ∀ᶠ i in U, Agreement p n (x i ≫ a) (x i ≫ b) := by
  obtain ⟨Y,c,d,hc,he,ha,z,hz,hz'⟩ := h
  let v := pullback.lift c d he
  let u := pullback.lift a b e
  have H : z ≫ v = limitPoint U x ≫ u := by
    apply pullback.hom_ext <;> simp only [u,v,Category.assoc,pullback.lift_fst,pullback.lift_snd,hz,hz']
  haveI : LocallyOfFiniteType (v ≫ pullback.fst p p ≫ p) := by
    rw [← Category.assoc,show v ≫ _ = c from pullback.lift_fst ..]
    exact hc
  haveI := locallyOfFiniteType_of_comp v (pullback.fst p p ≫ p)
  let r := pullback.snd v u
  have hev := eventual_lift U (a ≫ p) j x hx r (pullback.lift z (limitPoint U x) H)
    (pullback.lift_snd ..)
  filter_upwards [hev] with i hi
  obtain ⟨t,ht⟩ := hi
  have eq : (t ≫ pullback.fst v u) ≫ v = x i ≫ u := by
    rw [Category.assoc,pullback.condition,← Category.assoc,show t ≫ _ = x i from ht]
  have hl := congrArg (· ≫ pullback.fst p p) eq
  have hr := congrArg (· ≫ pullback.snd p p) eq
  simp only [Category.assoc,u,v,pullback.lift_fst,pullback.lift_snd] at hl hr
  rw [← hl,← hr,← Category.assoc,← Category.assoc t]
  exact ha.pull _

end
end ConjectureE.Ultra
