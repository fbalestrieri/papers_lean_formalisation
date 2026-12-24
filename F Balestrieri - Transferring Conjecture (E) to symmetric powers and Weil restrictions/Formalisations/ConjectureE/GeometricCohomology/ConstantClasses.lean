import ConjectureE.GeometricCohomology.SingularDirectImage
import ConjectureE.GeometricCohomology.StalkEvaluation

/-! # Constant classes and degree zero direct image stalks -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Direct

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

open Cohomology
open Excision
variable {K : Type} [Field K] {X Y Z B U : TopCat.{0}} {n : ℕ}
    {f : X ⟶ B} {x : B}

variable {V W : Opens B}

open scoped Simplicial

def constant (X : TopCat.{0}) (K : Type) [Field K] :
    K →ₗ[K] Singular X K 0 :=
  (LinearMap.id : K →ₗ[K] K).smulRight (cls (constZero (Sing X) 1))

theorem constant_apply (a : K) :
    constant X K a = cls (constZero (Sing X) a) := by
  change a • (boundaries (chains X) K 0).mkQ (constZero (Sing X) 1) = _
  rw [← map_smul]
  apply congrArg cls
  apply Subtype.ext
  apply simplex_ext (P := Sing X)
  intro t
  change a * (assign (Sing X) (fun _ : (Sing X) _⦋0⦌ => (1 : K)) (simplex (Sing X) t)) =
      assign (Sing X) (fun _ : (Sing X) _⦋0⦌ => a) (simplex (Sing X) t)
  rw [assign_simplex,assign_simplex,mul_one]

theorem constant_bijective (X : TopCat.{0}) [PathConnectedSpace X] (K : Type) [Field K] :
    Function.Bijective (constant X K) := by
  let t : (Sing X) _⦋0⦌ :=
    ULift.up (TopCat.ofHom (ContinuousMap.const (Domain 0) (Classical.arbitrary X)))
  have he : Function.LeftInverse (zeroEquiv (K := K) t) (constant X K) := by
    intro a
    rw [constant_apply]
    exact assign_simplex (Sing X) (fun _ => a) t
  exact ⟨he.injective,fun u => ⟨_,(zeroEquiv t).injective (he _)⟩⟩

theorem restrict_constant (i : Y ⟶ X) (a : K) :
    restrict i K 0 (constant X K a) = constant Y K a := by
  rw [constant_apply,constant_apply]
  change cls (cycleMap (push i) (RingHom.id K) 0 (constZero (Sing X) a)) = _
  apply congrArg cls
  apply Subtype.ext
  apply simplex_ext (P := Sing Y)
  intro t
  change assign (Sing X) (fun _ : (Sing X) _⦋0⦌ => a)
      (((SSet.chainComplexMap (TopCat.toSSet.map i) (ModuleCat.of ℤ ℤ)).f 0).hom (simplex (Sing Y) t)) =
    assign (Sing Y) (fun _ : (Sing Y) _⦋0⦌ => a) (simplex (Sing Y) t)
  rw [simplex_map,assign_simplex,assign_simplex]

abbrev trivialPresheaf (B : TopCat.{0}) (K : Type) [Field K] :
    B.Presheaf (ModuleCat.{0} K) :=
  (Functor.const _).obj (ModuleCat.of K K)

theorem trivial_stalk (K : Type) [Field K] (x : B) :
    IsIso ((trivialPresheaf B K).germ ⊤ x trivial) := by
  let e : Evaluation (trivialPresheaf B K) x K :=
    ⟨fun _ _ => 𝟙 _,fun _ _ => Category.id_comp _⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · exact (show Function.LeftInverse e.linear ((trivialPresheaf B K).germ ⊤ x trivial) from
      fun a => e.on_germ _ _ a).injective
  · intro s
    obtain ⟨V,h,a,rfl⟩ := (trivialPresheaf B K).exists_germ_eq s
    exact ⟨a,((trivialPresheaf B K).germ_res_apply (homOfLE le_top) x h a).symm⟩

end Node.Direct

end
end ConjectureE.GeometricCohomology
