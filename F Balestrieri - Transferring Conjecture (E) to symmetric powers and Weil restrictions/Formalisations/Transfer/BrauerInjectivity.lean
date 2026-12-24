import Transfer.BrauerNorm
import Transfer.BrauerDescent

/-! # Injectivity of restriction modulo constants over disjoint extensions -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer
open SheafLift SheafLift.RootTrace Infinitesimal Brauer
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {k L : Type} [Field k] [Field L] [Algebra k L] {X : Scheme.{0}} (p : X ⟶ space k) {n : ℕ}

variable [NumberField k] [Module.Finite k L] {M : Level k}

/-- If restriction is constant, remove the corresponding field class before
passing to the geometric Kummer group. -/
theorem constant_of_restrict_of_finite [Finite (ModuloConstants p)] (hp : Variety p)
    (hM : PicardStage p M) (disj : IsField (M ⊗[k] L))
    (x : Br X) (y : FieldBr L)
    (he : brauerPullback (extensionStructure L p) y = brauerPullback (extensionProjection L p) x) :
    modConstants p x = 0 := by
  letI : NumberField L := NumberField.of_module_finite k L
  let n := addOrderOf x * addOrderOf y
  have hn : 0 < n := Nat.mul_pos (Brauer.torsion x).addOrderOf_pos (Brauer.torsion y).addOrderOf_pos
  have hx : n • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right _ _)
  have hy : n • y = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_left _ _)
  obtain ⟨v,hv⟩ := kummer_lift_of_charZero X n p hn x hx
  obtain ⟨w,hw⟩ := kummer_lift_of_charZero (space L) n (𝟙 _) hn y hy
  have hx' : kummerBrauer X n hn v = x := Subtype.ext hv
  have hy' : kummerBrauer _ n hn w = y := Subtype.ext hw
  let z := rootsPullback (extensionProjection L p) n 2 v -
    rootsPullback (extensionStructure L p) n 2 w
  have hz : kummerBrauer _ n hn z = 0 := by
    dsimp only [z]
    rw [map_sub,← kummerBrauer_natural,← kummerBrauer_natural,
      hx',hy',he,sub_self]
  haveI := power_epi (extensionStructure L p) hn
  obtain ⟨t,ht⟩ := Pic.of_kernel z (congrArg Subtype.val hz)
  let a : L →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  rw [← hx']
  apply constant_of_boundary_of_finite p hp hM disj hn a t
  rw [ht]
  dsimp only [z]
  rw [map_sub,← AddMonoidHom.comp_apply,← rootsPullback_comp,scalarMap_fst,
    ← AddMonoidHom.comp_apply,← rootsPullback_comp,scalarMap_snd,rootsPullback_comp,
    AddMonoidHom.comp_apply]
  have hzero : rootsPullback (spec a.toRingHom) n 2 w = 0 :=
    (Brauer.higher_cohomology_zero (AlgebraicClosure k) _ 1).elim _ _
  rw [hzero,map_zero,sub_zero]

/-- Injectivity holds on the entire Brauer quotient, independently of P. -/
theorem restrictModulo_injective_of_finite [Finite (ModuloConstants p)] (hp : Variety p)
    (hM : PicardStage p M) (disj : IsField (M ⊗[k] L)) :
    Function.Injective (restrictModulo p L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (Br₀ p) c
  change modConstants (extensionStructure L p) (brauerPullback (extensionProjection L p) x) = 0 at hc
  obtain ⟨y,hy⟩ := (QuotientAddGroup.eq_zero_iff _).mp hc
  exact constant_of_restrict_of_finite p hp hM disj x y hy

end
end ConjectureE.Transfer
