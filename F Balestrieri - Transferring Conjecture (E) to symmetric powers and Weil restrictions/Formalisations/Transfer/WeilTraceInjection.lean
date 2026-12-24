import Transfer.WeilAxisConjugates
import Transfer.WeilKummerSplit

/-! # Injectivity of the single Weil trace modulo constants

The section over an auxiliary splitting field detects the original
class. The geometric Kummer decomposition ensures that the detection
is independent of the embedding of this field over K.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Weil.Kummer
open SheafLift SheafLift.Third SheafLift.RootTrace Infinitesimal Brauer
open ConjectureE.Weil ProjectiveWeil WeilEvaluation
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Algebra k K] [Module.Finite k K]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ space K)
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

local notation "R" => gluedScheme b p (i := j)
local notation "W" => structureMap b p (i := j)
local notation "ε" => ProjectiveWeil.evaluation b p (i := j)

/-- Pullback by evaluation followed by corestriction detects constants. -/
theorem single_injective (hp : Variety p) (hz : ∀ n : ℕ, 0 < n → FirstZero p n) :
    Function.Injective (traceModulo W p ε (evaluation_over b p)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (Br₀ p) t
  change modConstants W (ConjectureE.Weil.trace W ε z) = 0 at ht
  obtain ⟨c,hc⟩ := (QuotientAddGroup.eq_zero_iff (N := Br₀ W) _).mp ht
  let n := addOrderOf z * addOrderOf c
  have hn : 0 < n := Nat.mul_pos (Brauer.torsion z).addOrderOf_pos (Brauer.torsion c).addOrderOf_pos
  have hz' : n • z = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right _ _)
  have hc' : n • c = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_left _ _)
  obtain ⟨u,hu⟩ := kummer_lift_of_charZero X n p hn z hz'
  obtain ⟨w,hw⟩ := kummer_lift_of_charZero (space k) n (𝟙 _) hn c hc'
  have hu' : kummerBrauer _ n hn u = z := Subtype.ext hu
  have hw' : kummerBrauer _ n hn w = c := Subtype.ext hw
  let v := transferRoots W ε n u - rootsPullback W n 2 w
  have hv : kummerBrauer R n hn v = 0 := by
    unfold v
    rw [map_sub,transferRoots_brauer,hu',← kummerBrauer_natural,hw',hc,sub_self]
  obtain ⟨E,_,_,_,_,_,_,x,hx⟩ := Axis.common_field K W (variety b p j hp)
  obtain ⟨s⟩ := Axis.section_exists p b j x hx
  let a : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  change modConstants p z = 0
  rw [← hu']
  refine constant_by_axis p W hp hz s.f ?_ hn v hv u a (s.extract (evaluation_over b p) a u w)
  intro m hm
  exact s.same (evaluation_over b p)
    (decomposition_over b p j (closureEmbedding K) hp hm (hz m hm)).2.2

theorem single_bijective (hp : Variety p) (hz : ∀ n : ℕ, 0 < n → FirstZero p n) :
    Function.Bijective (traceModulo W p ε (evaluation_over b p)) :=
  ⟨single_injective b p j hp hz,single_generation b p j hp hz⟩

end
end ConjectureE.Transfer.Weil.Kummer
