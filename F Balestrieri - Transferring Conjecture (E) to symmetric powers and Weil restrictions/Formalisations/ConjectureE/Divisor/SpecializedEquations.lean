import ConjectureE.Divisor.StalkDivisors
import ConjectureE.PowerFree.PowerFree

/-! # Specialization of bounded equations in local rings -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder
open scoped nonZeroDivisors
namespace ConjectureE.Divisor
open CurveMap Infinitesimal SheafLift UniqueFactorizationMonoid
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}}

variable {x y : X}

theorem stalk_localized (h : y ⤳ x) : SpreadCover.Localized (X.presheaf.stalkSpecializes h) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have hy : y ∈ U := h.mem_open U.isOpen hx
  let M := (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  let N := (hU.primeIdealOf ⟨y,hy⟩).asIdeal.primeCompl
  have hMN : M ≤ N := by
    intro a ha
    unfold M at ha
    unfold N
    rw [hU.primeIdealOf_eq_map_closedPoint] at ha ⊢
    change ¬ ¬ IsUnit (X.presheaf.germ U x hx a) at ha
    change ¬ ¬ IsUnit (X.presheaf.germ U y hy a)
    rw [← X.presheaf.germ_stalkSpecializes hx h]
    exact fun hn => ha fun hu => hn (hu.map (X.presheaf.stalkSpecializes h).hom)
  letI : Algebra Γ(X,U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  letI : Algebra Γ(X,U) (X.presheaf.stalk y) := (X.presheaf.germ U y hy).hom.toAlgebra
  letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  haveI : IsScalarTower Γ(X,U) (X.presheaf.stalk x) (X.presheaf.stalk y) := by
    apply IsScalarTower.of_algebraMap_eq'
    exact congrArg CommRingCat.Hom.hom (X.presheaf.germ_stalkSpecializes hx h).symm
  haveI : IsLocalization M (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x,hx⟩
  haveI : IsLocalization N (X.presheaf.stalk y) := hU.isLocalization_stalk ⟨y,hy⟩
  exact ⟨_,IsLocalization.isLocalization_of_submonoid_le _ _ M N hMN⟩

theorem form_spec [IsIntegral X] (h : y ⤳ x) (a : X.presheaf.stalk x) :
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.stalkSpecializes h a) =
      algebraMap (X.presheaf.stalk x) X.functionField a := by
  let hy : genericPoint X ⤳ y := (genericPoint_spec X).specializes trivial
  exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
    (X.presheaf.stalkSpecializes_comp hy h)) a

theorem bounded_spec [IsIntegral X] (h : y ⤳ x) {a : X.presheaf.stalk x} {m : ℕ}
    (ha : PowerFree.Bounded m a) : PowerFree.Bounded m (X.presheaf.stalkSpecializes h a) := by
  obtain ⟨M,hl⟩ := stalk_localized h
  letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  haveI : IsLocalization M (X.presheaf.stalk y) := hl
  obtain ⟨d,hd,hr,he⟩ := ha
  let i := algebraMap (X.presheaf.stalk x) (X.presheaf.stalk y)
  refine ⟨i d,fun h0 => hd (IsFractionRing.injective _ X.functionField ?_),?_,?_⟩
  · rw [← form_spec h d,show X.presheaf.stalkSpecializes h d = 0 from h0,map_zero,map_zero]
  · rw [isRadical_iff_span_singleton,← Set.image_singleton,← Ideal.map_span,
      ← Ideal.radical_eq_iff,← IsLocalization.map_radical M _,
      (isRadical_iff_span_singleton.mp hr).radical]
  · rw [← map_pow]
    exact map_dvd i he

end
end ConjectureE.Divisor
