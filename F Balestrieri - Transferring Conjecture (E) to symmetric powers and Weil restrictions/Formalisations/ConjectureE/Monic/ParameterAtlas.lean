import ConjectureE.Monic.MonicTests

/-! # The affine parameter space over a projective atlas -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Monic
open ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {k I S : Type} [Field k] [SemilatticeInf S]
    {p : X ⟶ Spec (.of k)} {D : ChartRings S} {L : Equations D I} {m d : ℕ}
    (ι : Type)

namespace Parameters
open MvPolynomial

attribute [local instance] MvPolynomial.algebraMvPolynomial

abbrev ground (k : Type) [Field k] :=
  Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial ι k)))

abbrev family (p : X ⟶ Spec (.of k)) := pullback p (ground ι k)
abbrev first (p : X ⟶ Spec (.of k)) := pullback.fst p (ground ι k)
abbrev second (p : X ⟶ Spec (.of k)) := pullback.snd p (ground ι k)

theorem affine_square {R : Type} [CommRing R] (f : k →+* R) :
    IsPullback (Spec.map (CommRingCat.ofHom (C (σ := ι) (R := R))))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map f)))
      (Spec.map (CommRingCat.ofHom f)) (ground ι k) := by
  letI := f.toAlgebra
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k R (MvPolynomial ι k) (MvPolynomial ι R))

theorem map_comp_C {R B : Type} [CommRing R] [CommRing B] (f : R →+* B) :
    (MvPolynomial.map f).comp (C (σ := ι)) = C.comp f :=
  RingHom.ext (MvPolynomial.map_C f)

variable {ι}

theorem eval_ground (a : ι → k) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval a)) ≫ ground ι k = 𝟙 (Spec (.of k)) := by
  rw [ground,← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r =>
    MvPolynomial.eval_C (R := k) (f := a) (a := r)))

/-- The graph of a parameter over the ground field. -/
def graph (p : X ⟶ Spec (.of k)) (a : ι → k) : X ⟶ family ι p :=
  pullback.lift (𝟙 X) (p ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))) (by
    rw [Category.id_comp,Category.assoc,eval_ground,Category.comp_id])

@[reassoc] theorem graph_first (a : ι → k) : graph p a ≫ first ι p = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc] theorem graph_second (a : ι → k) :
    graph p a ≫ second ι p = p ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval a)) :=
  pullback.lift_snd _ _ _

theorem graph_square (a : ι → k) :
    IsPullback (graph p a) p (second ι p) (Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))) := by
  apply IsPullback.mk' (graph_second _)
  · intro Y u v e _
    simpa only [Category.assoc,graph_first,Category.comp_id] using
      congrArg (· ≫ first ι p) e
  intro Y u v e
  have E : v = (u ≫ first ι p) ≫ p := by
    have e' := congrArg (· ≫ ground ι k) e
    dsimp only at e'
    rw [Category.assoc,Category.assoc,eval_ground,Category.comp_id] at e'
    rw [Category.assoc,first,pullback.condition]
    exact e'.symm
  refine ⟨u ≫ first ι p,?_,E.symm⟩
  apply pullback.hom_ext
  · rw [Category.assoc,graph_first,Category.comp_id]
  · rw [Category.assoc,graph_second,← Category.assoc,← E,e]

end Parameters
end
end ConjectureE.Monic
