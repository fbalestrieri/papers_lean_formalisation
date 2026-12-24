import ConjectureE.DivisionTheory.DescentRepresentative
import ConjectureE.DivisionTheory.DescentInjection
import ConjectureE.ComparisonTheory.GeometricKummerFiniteness

/-! # Kummer comparison in degree one under extension to the complex numbers -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory
open SheafLift Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ space k} {i : Y ⟶ X}
    {E F : Level k} {n : ℕ}
open SheafLift.RootTrace SheafLift.Spread
open ConjectureEGeometry.ComplexPoints GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.Cohomology GeometricCohomology.Jet.Analytification
open GeometricCohomology.Lefschetz.Analytic ComparisonTheory
variable {q : Y ⟶ Spec CField} {s : Spec CField ⟶ space k}

theorem rigid_one {t : X ⟶ Spec CField} [Smooth t] [Smooth q] [IsSeparated t] [IsSeparated q]
    [QuasiCompact t] [QuasiCompact q] [AlgebraicGeometry.IsIntegral Y] [NeZero n]
    (y z : Pt q) (a : H (pullback t q) n 1) :
    rootsPullback (slice t y) n 1 a = rootsPullback (slice t z) n 1 a := by
  haveI := Connected.path_connected q
  obtain ⟨H⟩ := slice_homotopy t (PathConnectedSpace.somePath y z)
  apply (betti_iso t n 1 (by decide)).1
  rw [Comparison.betti_pull _ (slice_eq t y),Comparison.betti_pull _ (slice_eq t z)]
  exact restrict_homotopy H _

variable [IsAlgClosed k]

theorem specialise_one [Smooth q] [IsSeparated q] [QuasiCompact q]
    [NeZero n] (h : IsPullback i q p s)
    (F : Stage s) [Smooth F.down] (t : space k ⟶ F.base) (ht : t ≫ F.down = 𝟙 _)
    (a : RootTrace.H (pullback p F.down) n 1) :
    rootsPullback (liftPoint h F) n 1 a = rootsPullback i n 1
      (rootsPullback (atField p t ht) n 1 a) := by
  haveI := integral_extended F.down s
  haveI : IsAffineHom F.down := isAffineHom_of_isAffine _
  have ht' : (s ≫ t) ≫ F.down = s := by rw [Category.assoc,ht,Category.comp_id]
  have e := rigid_one (atComplex _ F.eq) (atComplex _ ht') (rootsPullback (expand h F.down) n 1 a)
  have hx : slice q (atComplex _ F.eq) ≫ expand h F.down = liftPoint h F := by
    apply pullback.hom_ext
    · rw [expand_left,liftPoint_fst]
    · rw [expand_right,liftPoint_snd]
  have hy : slice q (atComplex _ ht') ≫ expand h F.down = i ≫ atField p t ht := by
    apply pullback.hom_ext
    · rw [expand_left,Category.assoc,atField,pullback.lift_fst,Category.comp_id]
    · rw [expand_right,Category.assoc,atField,pullback.lift_snd,← Category.assoc i,h.w,Category.assoc]
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,hx,
    ← AddMonoidHom.comp_apply,← rootsPullback_comp,hy,rootsPullback_comp] at e
  exact e

variable [CharZero k]

theorem complex_one [Smooth p] [IsSeparated p] [QuasiCompact p]
    (h : IsPullback i q p s) (hn : 0 < n) :
    Function.Bijective (rootsPullback i n 1) := by
  refine ⟨injective_one h hn,?_⟩
  haveI : Smooth q := MorphismProperty.of_isPullback h inferInstance
  haveI : IsSeparated q := MorphismProperty.of_isPullback h inferInstance
  haveI : QuasiCompact q := MorphismProperty.of_isPullback h inferInstance
  haveI : NeZero n := ⟨hn.ne'⟩
  intro x
  obtain ⟨F,z,rfl⟩ := representative_one h hn x
  obtain ⟨G,hG⟩ := F.smooth
  obtain ⟨t,ht⟩ := Spread.rational (F.comp G).down
  have e := specialise_one h (F.comp G) t ht (rootsPullback (Spread.transition p F G) n 1 z)
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,liftPoint_transition] at e
  exact ⟨_,e.symm⟩

theorem complex_low [Smooth p] [IsSeparated p] [QuasiCompact p]
    (h : IsPullback i q p s) (hn : 0 < n) {r : ℕ} (hr : 0 < r) (hr' : r ≤ 2) :
    Function.Bijective (rootsPullback i n r) := by
  rcases Nat.eq_or_lt_of_le hr' with rfl | hr''
  · exact complex_change h hn
  · have e : r = 1 := by omega
    rw [e]
    exact complex_one h hn

end
end ConjectureE.DivisionTheory
