import ConjectureE.LineDescent.PointedSolution
import ConjectureE.SheafLift.KummerAmbient

/-! # Trivializing a multiplicative descent datum at a point of an affine cover -/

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

variable {X : Scheme.{0}} {U V R : X.Etale}

namespace UnitChart

abbrev unit (V : X.Etale) (d : Γ(V.left,⊤)ˣ) :=
  atTest (Injective.ι (multiplicativeGroup X)) V (sectionsUnits V (Additive.ofMul d))

theorem unit_injective (V : X.Etale) : Function.Injective (unit V) :=
  (atTest_injective _ _).comp (sectionsUnits V).injective

theorem unit_mul (x y : Γ(V.left,⊤)ˣ) : unit V (x*y) = unit V x + unit V y := by
  change atTest (Injective.ι _) V (sectionsUnits V (Additive.ofMul x + Additive.ofMul y)) = _
  rw [map_add,map_add]

theorem unit_res (l : R ⟶ V) (x : Γ(V.left,⊤)ˣ) :
    res _ l (unit V x) = unit R (Units.map l.left.appTop.hom.toMonoidHom x) := by
  rw [unit,← natural]
  exact congrArg (atTest (Injective.ι _) R) (map_unitSection l x)

theorem datum (l : V ⟶ U) (x : Sec (mid (multiplicativeGroup X)) V)
    (z : Sec (nextObj (multiplicativeGroup X)) U)
    (h : atTest (proj (multiplicativeGroup X)) _ x = res _ l z) :
    ∃ d, unit (pullback l l) d =
      res _ (pullback.snd l l) x - res _ (pullback.fst l l) x := by
  obtain ⟨y,hy⟩ := exact_at (multiplicativeGroup X) _
    (res _ (pullback.snd l l) x - res _ (pullback.fst l l) x)
    (by rw [map_sub,natural,natural,h,res_comp,res_comp,pullback.condition,sub_self])
  obtain ⟨d,rfl⟩ := (sectionsUnits _).surjective y
  exact ⟨d.toMul,hy⟩

abbrev ringMap (l : V ⟶ U) := l.left.appTop

theorem ring_comp {W : X.Etale} (a : R ⟶ V) (b : V ⟶ U) (c : R ⟶ W) (d : W ⟶ U)
    (e : a ≫ b = c ≫ d) : ringMap b ≫ ringMap a = ringMap d ≫ ringMap c := by
  have he : a.left ≫ b.left = c.left ≫ d.left := congrArg (fun m => m.left) e
  rw [ringMap,ringMap,ringMap,ringMap,← Scheme.Hom.comp_appTop,← Scheme.Hom.comp_appTop,he]

theorem ring_square {W : X.Etale} [IsAffine U.left] [IsAffine V.left] [IsAffine W.left]
    (a : V ⟶ U) (b : W ⟶ U) :
    IsPushout (ringMap a) (ringMap b) (ringMap (pullback.fst a b)) (ringMap (pullback.snd a b)) :=
  isPushout_appTop_of_isPullback (left_square a b)

theorem pointed [IsAffine U.left] [IsAffine V.left] (l : V ⟶ U)
    (x : Sec (mid (multiplicativeGroup X)) V) (d : Γ((pullback l l).left,⊤)ˣ)
    (hd : unit (pullback l l) d = res _ (pullback.snd l l) x - res _ (pullback.fst l l) x)
    (t : V.left) :
    ∃ b : Γ(V.left,⊤), t ∈ V.left.basicOpen b ∧
      (ringMap (pullback.snd l l)).hom b = (ringMap (pullback.fst l l)).hom b * d.val := by
  let i := pullback.fst l l
  let j := pullback.snd l l
  let f := pullback.fst j i
  let g := pullback.snd j i
  have he : (f ≫ i) ≫ l = (g ≫ j) ≫ l := by
    have e : i ≫ l = j ≫ l := pullback.condition
    have e' : f ≫ j = g ≫ i := pullback.condition
    rw [Category.assoc,e,← Category.assoc,e',Category.assoc,e,Category.assoc]
  let r := pullback.lift (f ≫ i) (g ≫ j) he
  have hr : r ≫ i = f ≫ i := pullback.lift_fst ..
  have hr' : r ≫ j = g ≫ j := pullback.lift_snd ..
  have h : Units.map (ringMap r).hom.toMonoidHom d =
      Units.map (ringMap f).hom.toMonoidHom d * Units.map (ringMap g).hom.toMonoidHom d := by
    apply unit_injective
    change unit _ (Units.map r.left.appTop.hom.toMonoidHom d) = _
    rw [unit_mul,← unit_res]
    change _ = unit _ (Units.map f.left.appTop.hom.toMonoidHom d) +
      unit _ (Units.map g.left.appTop.hom.toMonoidHom d)
    rw [← unit_res,← unit_res,hd]
    have H : f ≫ j = g ≫ i := pullback.condition
    simp only [map_sub,res_comp,show pullback.fst l l = i from rfl,show pullback.snd l l = j from rfl,
      hr,hr',H]
    abel
  haveI : IsAffineHom i.left := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (left_square l l).flip (isAffineHom_of_isAffine _)
  haveI : IsAffine (pullback l l).left := isAffine_of_isAffineHom i.left
  haveI := etale_arrow l
  let I := RingHom.ker (V.left.Γevaluation t).hom
  obtain ⟨b,hb,hb'⟩ := LineDescent.pointed_pushout (ring_square l l) (ring_square j i)
    (ringMap r) (ring_comp r i f i hr) (ring_comp r j g j hr')
    (HasRingHomProperty.appTop @Flat l.left inferInstance) d (congrArg Units.val h)
    I (RingHom.ker_ne_top _)
  exact ⟨b,(V.left.evaluation_ne_zero_iff_mem_basicOpen t (by trivial) b).mp hb,hb'⟩

end UnitChart

end
end ConjectureE.SheafLift
