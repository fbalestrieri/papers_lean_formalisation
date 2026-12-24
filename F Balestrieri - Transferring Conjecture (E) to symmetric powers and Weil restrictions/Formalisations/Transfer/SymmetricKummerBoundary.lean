import Transfer.SymmetricKummer
import Transfer.BrauerNorm

/-! # Detection of a Brauer class by the sum of its pullbacks on a power -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.SymmetricTrace
open Infinitesimal SheafLift SheafLift.RootTrace
open BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {k L ι : Type} [Field k] [Field L] {X V T U Y Z : Scheme.{0}}
    {p : X ⟶ space k} {s : T ⟶ space k} {π : ι → (T ⟶ X)}
    {n m d : ℕ}

open BrauerGeometry.Trace Brauer
variable {v : V ⟶ space k} [Nonempty (Fin m)] (D : Symmetric.Ordered p v (Fin m))
    [NumberField k]

section
variable [Algebra k L] (x : space L ⟶ X) (hx : x ≫ p = fieldExtensionMap L)
    (i : Fin m) (a : L →ₐ[k] AlgebraicClosure k)

/-- Pulling a line bundle on the power to a closed axis produces a stable
boundary, independently of any arithmetic finiteness hypothesis. -/
theorem stable_axis (hp : Variety p) (hz : FirstZeros p) (t : Pic.H D.P) :
    StableBoundary p a (cohomologicalPullback (closedAxis D x hx i) 1 t) := by
  intro l hl _ b
  haveI := power_epi D.b hl
  rw [← Pic.boundary_natural]
  exact axis_unchanged D x hx hp hz i hl _ b a

omit [Nonempty (Fin m)] [NumberField k] in
theorem extract_axis (u : H X n 2) (w : H (space k) n 2) :
    rootsPullback (scalarMap p a) n 2 (rootsPullback (closedAxis D x hx i) n 2
      ((∑ j, rootsPullback (D.π j) n 2 u) - rootsPullback D.b n 2 w)) =
        geomRestriction p n u := by
  let Ω := AlgebraicClosure k
  let g := scalarMap p a ≫ closedAxis D x hx i
  have hg : g ≫ D.b = geometricStructure p ≫ fieldExtensionMap Ω := by
    unfold g
    rw [Category.assoc,closedAxis_over,← Category.assoc,scalarMap_fst]
    exact pullback.condition
  have hw : rootsPullback (fieldExtensionMap Ω) n 2 w = 0 :=
    (Brauer.higher_cohomology_zero Ω _ 1).elim _ _
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,map_sub,← AddMonoidHom.comp_apply,
    ← rootsPullback_comp,hg,rootsPullback_comp (geometricStructure p) (fieldExtensionMap Ω),
    AddMonoidHom.comp_apply,hw,map_zero,sub_zero,
    map_sum,Finset.sum_eq_single i]
  · rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,Category.assoc,closedAxis_proj,
      if_pos rfl,scalarMap_fst]
  · intro j _ hj
    have hz : rootsPullback (spec a.toRingHom ≫ x) n 2 u = 0 :=
      (Brauer.higher_cohomology_zero Ω _ 1).elim _ _
    rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,Category.assoc,closedAxis_proj,
      if_neg hj,← Category.assoc,scalarMap_snd,Category.assoc,rootsPullback_comp,
      AddMonoidHom.comp_apply,hz,map_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim
end

/-- If the sum of the ordered pullbacks is constant, the original class
is constant. Choosing a closed point suffices for the axis argument. -/
theorem sum_detects (hp : Variety p) (hz : FirstZeros p) (b : Br X) (c : FieldBr k)
    (he : ∑ j, brauerPullback (D.π j) b = brauerPullback D.b c) :
    modConstants p b = 0 := by
  haveI := hp.integral p
  haveI := hp.proper p
  obtain ⟨y⟩ := ZeroCycle.closed_exists p
  let B : Type := X.residueField y.val
  letI : Algebra k B := (residueMap p y.val).toAlgebra
  haveI : Module.Finite k B := residueMap_finite p y
  haveI : NumberField B := NumberField.of_module_finite k B
  let x : space B ⟶ X := X.fromSpecResidueField y.val
  have hx : x ≫ p = fieldExtensionMap B := ZeroCycle.residue_over_base p y
  let a : B →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let i := Classical.arbitrary (Fin m)
  let r := addOrderOf b * addOrderOf c
  have hr : 0 < r := Nat.mul_pos (Brauer.torsion b).addOrderOf_pos (Brauer.torsion c).addOrderOf_pos
  have hb : r • b = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right _ _)
  have hc : r • c = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_left _ _)
  obtain ⟨u,hu⟩ := kummer_lift_of_charZero X r p hr b hb
  obtain ⟨w,hw⟩ := kummer_lift_of_charZero (space k) r (𝟙 _) hr c hc
  have hu' : kummerBrauer X r hr u = b := Subtype.ext hu
  have hw' : kummerBrauer _ r hr w = c := Subtype.ext hw
  let z := (∑ j, rootsPullback (D.π j) r 2 u) - rootsPullback D.b r 2 w
  have hzero : kummerBrauer D.P r hr z = 0 := by
    dsimp only [z]
    rw [map_sub,map_sum,← kummerBrauer_natural,hw',← he,sub_eq_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [← kummerBrauer_natural,hu']
  haveI := power_epi D.b hr
  haveI := power_epi (extensionStructure B p) hr
  obtain ⟨t,ht⟩ := Pic.of_kernel z (congrArg Subtype.val hzero)
  rw [← hu']
  apply constant_of_stable_boundary p hp hz hr a _ (stable_axis D x hx i a hp hz t) u
  rw [← Pic.boundary_natural,ht]
  exact (extract_axis D x hx i a u w).symm

end
end ConjectureE.Transfer.SymmetricTrace
