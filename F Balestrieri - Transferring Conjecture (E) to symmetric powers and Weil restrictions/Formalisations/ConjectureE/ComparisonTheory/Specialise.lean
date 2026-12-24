import ConjectureE.ComparisonTheory.Rigidity
import ConjectureE.GeometricCohomology.CompareSurjection
import ConjectureE.ComparisonTheory.SmoothModel

/-! # Specialisation of a Kummer class after extension to the complex numbers -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ComplexPoints

namespace ConjectureE.ComparisonTheory
open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.Cohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 760000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n r : ℕ}

open ProjectiveSpace SheafLift Infinitesimal SheafLift.Spread
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.KummerSequence
open Topology
open scoped unitInterval
variable {k : Type} [Field k]

variable {p : X ⟶ space k} {s : Spec CField ⟶ space k} {i : Y ⟶ X}
    {d : S ⟶ space k}

def atComplex (x : Spec CField ⟶ S) (hx : x ≫ d = s) : Pt (pullback.snd d s) :=
  ⟨pullback.lift x (𝟙 _) (hx.trans (Category.id_comp _).symm),
    (pullback.lift_snd ..).trans complex_id.symm⟩

def expand (h : IsPullback i q p s) (d : S ⟶ space k) :
    pullback q (pullback.snd d s) ⟶ pullback p d :=
  pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _ ≫ pullback.fst d s)
    (by rw [Category.assoc,h.w,← Category.assoc,pullback.condition,Category.assoc,
      Category.assoc,pullback.condition])

theorem expand_left (h : IsPullback i q p s) {x : Spec CField ⟶ S} (hx : x ≫ d = s) :
    (slice q (atComplex x hx) ≫ expand h d) ≫ pullback.fst p d = i := by
  rw [Category.assoc,expand,pullback.lift_fst,slice_fst_assoc]

theorem expand_right (h : IsPullback i q p s) {x : Spec CField ⟶ S} (hx : x ≫ d = s) :
    (slice q (atComplex x hx) ≫ expand h d) ≫ pullback.snd p d = q ≫ x := by
  rw [Category.assoc,expand,pullback.lift_snd,slice_snd_assoc]
  have e : morphism (atComplex x hx) ≫ pullback.fst d s = x := pullback.lift_fst ..
  rw [e]

def atField (p : X ⟶ space k) (t : space k ⟶ S) (ht : t ≫ d = 𝟙 _) : X ⟶ pullback p d :=
  pullback.lift (𝟙 _) (p ≫ t) (by rw [Category.id_comp,Category.assoc,ht,Category.comp_id])

variable [IsAlgClosed k]

theorem integral_extended [AlgebraicGeometry.IsIntegral S] (d : S ⟶ space k)
    (s : Spec CField ⟶ space k) : AlgebraicGeometry.IsIntegral (pullback d s) := by
  rw [← Spec.map_preimage s]
  exact Comparison.integral_over (e := (Spec.preimage s).hom) (.of_hasPullback _ _)

theorem specialise [Smooth q] [IsSeparated q] [QuasiCompact q]
    [NeZero n] (h : IsPullback i q p s) (eff : Effaceable q n 1)
    (F : Stage s) [Smooth F.down] (t : space k ⟶ F.base) (ht : t ≫ F.down = 𝟙 _)
    (a : RootTrace.H (pullback p F.down) n 2) :
    rootsPullback (liftPoint h F) n 2 a = rootsPullback i n 2
      (rootsPullback (atField p t ht) n 2 a) := by
  haveI := integral_extended F.down s
  haveI : IsAffineHom F.down := isAffineHom_of_isAffine _
  have ht' : (s ≫ t) ≫ F.down = s := by rw [Category.assoc,ht,Category.comp_id]
  have e := rigid eff (atComplex _ F.eq) (atComplex _ ht') (rootsPullback (expand h F.down) n 2 a)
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

end
end ConjectureE.ComparisonTheory
