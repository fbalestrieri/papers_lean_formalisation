import ConjectureE.SheafLift.CyclicTests

/-! # An affine test for local vanishing over a cyclic extension -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] field_etale
variable {X : Scheme.{0}} {K L H : Type} [Field K] [Field L] [Field H]
    [Algebra K L] [Algebra K H] [Algebra L H] [IsScalarTower K L H]

/-- A finite diagram on which to test points of the base. -/
structure CyclicDiagram (X : Scheme.{0}) where
  T : Scheme.{0}
  V : Scheme.{0}
  f : T ⟶ X
  e : V ⟶ pullback f f
  affineT : IsAffine T
  affineV : IsAffine V
  etaleT : Etale f
  etaleV : Etale e
  surjT : Surjective f
  surjV : Surjective e

namespace CyclicDiagram

attribute [instance] affineT affineV etaleT etaleV surjT surjV

def Soluble (D : CyclicDiagram X) (p : space K ⟶ X) (σ : L ≃ₐ[K] L) : Prop :=
  ∃ (y : space L ⟶ D.T) (z : space L ⟶ D.V),
    y ≫ D.f = spec (algebraMap K L) ≫ p ∧
    z ≫ D.e ≫ pullback.fst D.f D.f = y ∧
    z ≫ D.e ≫ pullback.snd D.f D.f = spec σ.toAlgHom.toRingHom ≫ y

variable [IsGalois K L]

theorem restrict_square (g : H ≃ₐ[K] H) :
    spec (algebraMap L H) ≫ spec (g.restrictNormal L).toAlgHom.toRingHom =
      spec g.toAlgHom.toRingHom ≫ spec (algebraMap L H) := by
  rw [spec_comp,spec_comp]
  exact congrArg spec (RingHom.ext fun x => g.restrictNormal_commutes L x)

theorem restrict_fixed [FiniteDimensional K L] (g : H ≃ₐ[K] H) :
    spec (g ^ Module.finrank K L).toAlgHom.toRingHom ≫ spec (algebraMap L H) =
      spec (algebraMap L H) := by
  rw [spec_comp]
  have e : (g ^ Module.finrank K L).restrictNormal L = 1 := by
    change AlgEquiv.restrictNormalHom L (g ^ Module.finrank K L) = 1
    rw [map_pow,← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  apply congrArg spec
  apply RingHom.ext
  intro x
  exact ((g ^ Module.finrank K L).restrictNormal_commutes L x).symm.trans
    (by rw [e]; rfl)

end CyclicDiagram

/-- A torsion class on a quasi-compact and quasi-separated scheme in
characteristic zero has a single diagram testing its local vanishing.
The two lifts need only exist over the smaller field. -/
theorem cyclic_diagram [CompactSpace X] [QuasiSeparatedSpace X]
    {k : Type} [Field k] [CharZero k] (u : X ⟶ space k) (b : Brauer X)
    {n : ℕ} (hn : 0 < n) (hb : n • b = 0) :
    ∃ D : CyclicDiagram X, ∀ {K L H : Type} [Field K] [Field L] [Field H]
      [Algebra K L] [Algebra K H] [Algebra L H] [IsScalarTower K L H]
      [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K H] [IsGalois K H]
      (g : H ≃ₐ[K] H), (∀ h, h ∈ Subgroup.zpowers g) →
      Module.finrank K H = Module.finrank K L * n →
      ∀ p : space K ⟶ X, D.Soluble p (g.restrictNormal L) → brauerPullback p b = 0 := by
  obtain ⟨c,hc⟩ := kummer_lift_of_charZero X n u hn b hb
  obtain ⟨a,ha⟩ := represented c
  obtain ⟨T,V,E,atT,atV,st,et,sv⟩ := difference_exists a
  let D : CyclicDiagram X := ⟨T.left,V.left,T.hom,E.pair,atT,atV,T.prop,et,st,sv⟩
  refine ⟨D,?_⟩
  intro K L H _ _ _ _ _ _ _ _ _ _ _ g gen deg p sol
  obtain ⟨y,z,hy,hz,hg⟩ := sol
  have hl : z ≫ E.l.left = y := by rw [← E.pair_fst]; exact hz
  have hr : z ≫ E.r.left = spec (g.restrictNormal L).toAlgHom.toRingHom ≫ y := by
    rw [← E.pair_snd]; exact hg
  have ho : orderOf g = Module.finrank K L * n :=
    (orderOf_eq_card_of_forall_mem_zpowers gen).trans ((IsGalois.card_aut_eq_finrank K H).trans deg)
  have he : kummerBrauer X n hn (classOf.{0} a) = b := by
    rw [ha]
    exact Subtype.ext hc
  rw [← he,kummerBrauer_natural]
  have zero := E.vanishes p (field_torsor K H) g gen _ ho (spec (algebraMap L H) ≫ y)
    (by
      change (_ ≫ y) ≫ D.f = spec (algebraMap K H) ≫ p
      rw [Category.assoc,hy,spec_comp_assoc,← IsScalarTower.algebraMap_eq K L H])
    (spec (algebraMap L H) ≫ z) (by rw [Category.assoc,hl]) (by
      rw [Category.assoc,hr,← Category.assoc,CyclicDiagram.restrict_square,Category.assoc]
      rfl) (by
      change spec (g ^ Module.finrank K L).toAlgHom.toRingHom ≫ _ = _
      rw [← Category.assoc,CyclicDiagram.restrict_fixed])
  rw [zero,map_zero]

end
end ConjectureE.SheafLift
