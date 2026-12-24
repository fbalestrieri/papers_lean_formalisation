import Transfer.WeilProductSection
import Transfer.WeilKummerProductDescent

/-! # Injectivity of the sum of projection pullbacks modulo constants

Coordinate sections defined over the residue field of a closed point
detect each summand. In particular no condition on the index of the
other product factors is required.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Weil.SchemeProduct
open SheafLift SheafLift.Third SheafLift.RootTrace Infinitesimal Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {I k : Type} [Field k] [NumberField k] [Fintype I] {X : I → Scheme.{0}} {Y : Scheme.{0}}
    {p : ∀ i, X i ⟶ space k} {q : Y ⟶ space k} (D : SchemeProduct p q) {n : ℕ}

local notation "F" => AlgebraicClosure k

namespace CoordinateSection

variable {D} {i : I} {E : Type} [Field E] [Algebra k E] (s : CoordinateSection D i E)

theorem same (hp : ∀ j, Variety (p j)) (hz : ∀ j, FirstZero (p j) n) (hn : 0 < n)
    (a b : E →ₐ[k] F) (z : H Y n 2) :
    rootsPullback (scalarMap (p i) a ≫ s.f) n 2 z =
      rootsPullback (scalarMap (p i) b ≫ s.f) n 2 z := by
  rw [← s.geometric_fst a,← s.geometric_fst b,← Kummer.pull_comp,← Kummer.pull_comp]
  exact Kummer.axes_agree (fun j => ((D.scalar F).proj j).val) i (geometricStructure (p i))
    _ _ (s.geometric_other a) (s.geometric_other b)
    ((s.geometric_fixed a).trans (s.geometric_fixed b).symm)
    (D.geometric hp hn hz).2.2 _

omit [NumberField k] in
theorem extract (a : E →ₐ[k] F) (x : ∀ j, H (X j) n 2) (c : H (space k) n 2) :
    rootsPullback (scalarMap (p i) a ≫ s.f) n 2
      ((∑ j, rootsPullback (D.proj j).val n 2 (x j)) - rootsPullback q n 2 c) =
        geomRestriction (p i) n (x i) := by
  have hc : (scalarMap (p i) a ≫ s.f) ≫ q =
      geometricStructure (p i) ≫ fieldExtensionMap F := by
    rw [Category.assoc,s.overBase,← Category.assoc,scalarMap_snd,Category.assoc,spec_over]
  have ho : Kummer.OffAxis (fun j => (D.proj j).val) i (geometricStructure (p i))
      (scalarMap (p i) a ≫ s.f) := by
    intro j hj
    obtain ⟨z,_,hz⟩ := s.other j hj
    refine ⟨spec a.toRingHom ≫ z,?_⟩
    rw [Category.assoc,hz,← Category.assoc,scalarMap_snd,Category.assoc]
  rw [map_sub,Kummer.pull_comp,hc,Kummer.constant_zero,sub_zero,Kummer.axis_sum _ _ _ _ ho,
    Category.assoc,s.fixed,scalarMap_fst]

end CoordinateSection

theorem brauerSum_injective (hp : ∀ i, Variety (p i)) (hq : Variety q)
    (hz : ∀ i, ∀ n : ℕ, 0 < n → FirstZero (p i) n) :
    Function.Injective D.brauerSum := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  choose z hz' using fun i => QuotientAddGroup.mk'_surjective (Br₀ (p i)) (b i)
  rw [← funext hz'] at hb ⊢
  change ∑ i, modConstants q (brauerPullback (D.proj i).val (z i)) = 0 at hb
  rw [← map_sum] at hb
  obtain ⟨c,hc⟩ := (QuotientAddGroup.eq_zero_iff (N := Br₀ q) _).mp hb
  let n := addOrderOf c * ∏ i, addOrderOf (z i)
  have hn : 0 < n := Nat.mul_pos (Brauer.torsion c).addOrderOf_pos
    (Finset.prod_pos fun i _ => (Brauer.torsion (z i)).addOrderOf_pos)
  have hc' : n • c = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right _ _)
  have he (i : I) : n • z i = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => addOrderOf (z j)) (Finset.mem_univ i)) _)
  obtain ⟨w,hw⟩ := kummer_lift_of_charZero (space k) n (𝟙 _) hn c hc'
  have hw' : kummerBrauer _ n hn w = c := Subtype.ext hw
  choose x hx using fun i => kummer_lift_of_charZero (X i) n (p i) hn (z i) (he i)
  have hx' (i) : kummerBrauer _ n hn (x i) = z i := Subtype.ext (hx i)
  let u := (∑ j, rootsPullback (D.proj j).val n 2 (x j)) - rootsPullback q n 2 w
  have hu : kummerBrauer Y n hn u = 0 := by
    unfold u
    rw [map_sub,map_sum,← kummerBrauer_natural,hw',hc,sub_eq_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [← kummerBrauer_natural,hx']
  haveI := hq.nonempty q
  haveI := hq.proper q
  obtain ⟨y⟩ := ZeroCycle.closed_exists q
  let E : Type := Y.residueField y.val
  letI : Algebra k E := (residueMap q y.val).toAlgebra
  haveI : Module.Finite k E := residueMap_finite q y
  let a : E →ₐ[k] F := IsAlgClosed.lift
  funext i
  obtain ⟨s⟩ := D.coordinate_section i E (Y.fromSpecResidueField y.val)
    (ZeroCycle.residue_over_base q y)
  change modConstants (p i) (z i) = 0
  rw [← hx' i]
  exact Kummer.constant_by_axis (p i) q (hp i) (hz i) s.f
    (fun m hm => s.same hp (fun j => hz j m hm) hm) hn u hu (x i) a (s.extract a x w)

theorem brauerSum_bijective (hp : ∀ i, Variety (p i)) (hq : Variety q)
    (hz : ∀ i, ∀ n : ℕ, 0 < n → FirstZero (p i) n) :
    Function.Bijective D.brauerSum :=
  ⟨D.brauerSum_injective hp hq hz,D.brauerSum_surjective hp hq hz⟩

end
end ConjectureE.Transfer.Weil.SchemeProduct
