import ConjectureE.EtaleLine.ReciprocalChart
import ConjectureE.EtaleLine.PoleBound

/-! # Lifting a projective line in a finite étale cover -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace ConjectureE.EtaleLine
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R]

variable {T Y : Scheme.{0}} {p : T ⟶ Y} {a : Spec (.of R[X]) ⟶ Y}

def atCoord (r : R) : Spec (.of R) ⟶ Spec (.of R[X]) :=
  Spec.map (CommRingCat.ofHom (evalRingHom r))

def punctured (u : R[X] →ₐ[R] Torus R) : Spec (.of (Torus R)) ⟶ Spec (.of R[X]) :=
  Spec.map (CommRingCat.ofHom u.toRingHom)

theorem direct_loc :
    @IsLocalization.Away _ _ X (Torus R) _ (direct R).toRingHom.toAlgebra := by
  rw [show (direct R).toRingHom.toAlgebra = (inferInstance : Algebra R[X] (Torus R))
    from Algebra.algebra_ext _ _ (fun _ => rfl)]
  infer_instance

theorem pointed_chart (B : Disc.FiniteChart p a) [Algebra R B.ring]
    [IsScalarTower R R[X] B.ring] (s : Spec (.of R) ⟶ T) (hs : s ≫ p = atCoord 1 ≫ a) :
    ∃ b : B.ring →ₐ[R] R, b (coord R B.ring) = 1 ∧
      Spec.map (CommRingCat.ofHom b.toRingHom) ≫ B.lift = s := by
  let l := B.sq.lift s (atCoord 1) hs
  let f := Spec.preimage l
  have he : f.hom.comp (algebraMap R[X] B.ring) = evalRingHom (1 : R) := by
    have e : CommRingCat.ofHom (algebraMap R[X] B.ring) ≫ f =
        CommRingCat.ofHom (evalRingHom (1 : R)) := by
      apply Spec.map_injective
      rw [Spec.map_comp,show Spec.map f = l from Spec.map_preimage l]
      exact B.sq.lift_snd _ _ _
    exact congrArg CommRingCat.Hom.hom e
  let b : B.ring →ₐ[R] R :=
    { f.hom with
      commutes' := fun r => by
        change f.hom (algebraMap R B.ring r) = r
        rw [IsScalarTower.algebraMap_apply R R[X] B.ring, ← RingHom.comp_apply,he]
        exact eval_C }
  refine ⟨b,?_,?_⟩
  · exact (DFunLike.congr_fun he X).trans eval_X
  · change Spec.map f ≫ B.lift = s
    rw [show Spec.map f = l from Spec.map_preimage l]
    exact B.sq.lift_fst _ _ _

theorem extended_chart (B : Disc.FiniteChart p a) [Algebra R B.ring]
    [IsScalarTower R R[X] B.ring] (b : B.ring →ₐ[R] R) (u : B.ring →ₐ[R[X]] R[X])
    (hu : ∀ t, (u t).eval 1 = b t) :
    ∃ t : Spec (.of R[X]) ⟶ T, t ≫ p = a ∧
      atCoord 1 ≫ t = Spec.map (CommRingCat.ofHom b.toRingHom) ≫ B.lift := by
  let f := Spec.map (CommRingCat.ofHom u.toRingHom)
  have he : f ≫ Disc.base R[X] B.ring = 𝟙 _ := by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext u.comp_algebraMap)
  refine ⟨f ≫ B.lift,?_,?_⟩
  · rw [Category.assoc,B.sq.w,← Category.assoc,he,Category.id_comp]
  · rw [← Category.assoc, atCoord]
    dsimp only [f]
    rw [← Spec.map_comp]
    exact congrArg (fun r : B.ring ⟶ CommRingCat.of R => Spec.map r ≫ B.lift)
      (CommRingCat.hom_ext (RingHom.ext hu))

/-- Over any ℚ-algebra, a family parametrized by the affine line that
extends in the reciprocal coordinate lifts through a finite étale cover
as soon as the value at 1 lifts. -/
theorem lift_line [Algebra ℚ R] [IsFinite p] [Etale p]
    (a' : Spec (.of R[X]) ⟶ Y)
    (compatible : punctured (direct R) ≫ a = punctured (reciprocal R) ≫ a')
    (s : Spec (.of R) ⟶ T) (hs : s ≫ p = atCoord 1 ≫ a) :
    ∃ t : Spec (.of R[X]) ⟶ T, t ≫ p = a ∧ atCoord 1 ≫ t = s := by
  let B := Disc.FiniteChart.ofFinite p a
  let C := Disc.FiniteChart.ofFinite p a'
  let W := Disc.FiniteChart.ofFinite p (punctured (direct R) ≫ a)
  letI : Algebra R B.ring := Algebra.compHom _ (algebraMap R R[X])
  letI : Algebra R C.ring := Algebra.compHom _ (algebraMap R R[X])
  letI : Algebra R W.ring := Algebra.compHom _ (algebraMap R (Torus R))
  haveI : IsScalarTower R R[X] B.ring := .of_algebraMap_eq' rfl
  haveI : IsScalarTower R R[X] C.ring := .of_algebraMap_eq' rfl
  haveI : IsScalarTower R (Torus R) W.ring := .of_algebraMap_eq' rfl
  obtain ⟨f,hf,lf⟩ := chart_restrict B (direct R)
    direct_loc rfl W
  obtain ⟨g,hg,lg⟩ := chart_restrict C (reciprocal R) reciprocal_loc compatible.symm W
  have inv : f (coord R B.ring) * g (coord R C.ring) = 1 := by
    rw [hf,hg,← map_mul,direct_inv,map_one]
  obtain ⟨et,fl⟩ := chart_etale B
  haveI := (chart_etale C).1
  obtain ⟨b,hb,eb⟩ := pointed_chart B s hs
  obtain ⟨u,hu⟩ := extend_at_one b hb (diff_nilpotent f g inv lf lg)
  obtain ⟨t,ht,e⟩ := extended_chart B b u hu
  exact ⟨t,ht,e.trans eb⟩

end
end ConjectureE.EtaleLine
