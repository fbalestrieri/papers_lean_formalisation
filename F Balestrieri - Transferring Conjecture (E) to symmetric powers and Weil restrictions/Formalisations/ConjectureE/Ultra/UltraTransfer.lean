import ConjectureE.Ultra.UltraPoints

/-! # Transfer of cyclic tests from a single affine chart -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {ι k : Type} [Field k] (U : Ultrafilter ι)
    {X W : Scheme.{0}} [IsAffine W]
    {K L : ι → Type} [∀ i, Field (K i)] [∀ i, Field (L i)]
    [∀ i, Algebra (K i) (L i)]

/-- The projections from the second cover are tested on its
pullback to the affine chart of the original point. Separatedness
of the base ensures this additional scheme is affine. -/
theorem transfer_diagram (p : X ⟶ space k) [IsSeparated p] [LocallyOfFiniteType p]
    (D : CyclicDiagram X) (u : W ⟶ X) [IsOpenImmersion u]
    (j : ∀ i, k →+* K i) (x : ∀ i, space (K i) ⟶ W) (σ : ∀ i, L i ≃ₐ[K i] L i)
    (hx : ∀ i, x i ≫ u ≫ p = spec (j i))
    (y : space (Product U L) ⟶ D.T) (z : space (Product U L) ⟶ D.V)
    (hy : y ≫ D.f = spec (map U (fun i => algebraMap (K i) (L i))) ≫ limitPoint U x ≫ u)
    (hz : z ≫ D.e ≫ pullback.fst D.f D.f = y)
    (ez : z ≫ D.e ≫ pullback.snd D.f D.f =
      spec (map U (fun i => (σ i).toAlgHom.toRingHom)) ≫ y) :
    ∀ᶠ i in U, D.Soluble (x i ≫ u) (σ i) := by
  let l := D.e ≫ pullback.fst D.f D.f
  let r := D.e ≫ pullback.snd D.f D.f
  let v := l ≫ D.f
  let t (i : ι) := spec (algebraMap (K i) (L i)) ≫ x i
  have ev : z ≫ v = limitPoint U t ≫ u := by
    rw [show v = l ≫ D.f from rfl,← Category.assoc,show z ≫ l = y from hz,hy,
      ← Category.assoc,limit_comp]
  haveI : Etale v := by unfold v l; infer_instance
  haveI : IsAffineHom (u ≫ p) := isAffineHom_of_isAffine _
  haveI : IsAffineHom u := IsAffineHom.of_comp u p
  let d := pullback.snd v u
  let a := pullback.fst v u
  have e : (a ≫ l) ≫ D.f ≫ p = d ≫ u ≫ p := by
    rw [Category.assoc,← Category.assoc l]
    exact pullback.condition_assoc (f := v) (g := u) p
  have e' : (a ≫ r) ≫ D.f ≫ p = d ≫ u ≫ p := by
    rw [← e]
    simp only [r,l,Category.assoc,pullback.condition_assoc]
  haveI : LocallyOfFiniteType d := by unfold d; infer_instance
  let c (i : ι) := (algebraMap (K i) (L i)).comp (j i)
  have hc : ∀ i, t i ≫ u ≫ p = spec (c i) := by
    intro i
    unfold t
    rw [Category.assoc,hx,spec_comp]
  have hσ : ∀ i, (σ i).toAlgHom.toRingHom.comp (c i) = c i :=
    fun i => RingHom.ext fun w => (σ i).commutes (j i w)
  have H := affine_pair U (d ≫ u ≫ p) (u ≫ p) (D.f ≫ p)
    d (a ≫ l) (a ≫ r) rfl e e' c t _ hc hσ (pullback.lift z (limitPoint U t) ev)
    (pullback.lift_snd _ _ _) (by
      simp only [a,pullback.lift_fst_assoc]
      exact ez.trans (congrArg (_ ≫ ·) hz.symm))
  filter_upwards [H] with i hi
  obtain ⟨b,hb,eb⟩ := hi
  refine ⟨b ≫ a ≫ l,b ≫ a,?_,Category.assoc _ _ _,?_⟩
  · rw [Category.assoc,Category.assoc,show l ≫ D.f = v from rfl,
      show a ≫ v = d ≫ u from pullback.condition,← Category.assoc,hb]
    exact Category.assoc _ _ _
  rw [Category.assoc]
  exact eb

end
end ConjectureE.Ultra
