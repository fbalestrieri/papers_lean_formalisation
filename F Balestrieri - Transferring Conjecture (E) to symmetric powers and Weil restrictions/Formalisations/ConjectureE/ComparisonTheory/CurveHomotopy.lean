import Mathlib.Topology.Homotopy.Lifting

/-! # Moving a covering along a homotopy -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.BundleLeray

open CategoryTheory TopologicalSpace Topology Filter
open scoped unitInterval

variable {X Y B F : TopCat.{0}} {f : X ⟶ B} {g : Y ⟶ X} {U V : Set B}

namespace Motion

variable {A : Type} [TopologicalSpace A] {u v : C(A,X)} (hg : IsCoveringMap g)
    (H : u.Homotopy v)

def domain (g : Y ⟶ X) (u : C(A,X)) : Set (A × Y) := {z | g z.2 = u z.1}

def lifted : C(I × domain g u,Y) :=
  hg.liftHomotopy
    ⟨fun z => H (z.1,z.2.val.1),H.continuous.comp
      (continuous_fst.prodMk (continuous_snd.subtype_val.fst))⟩
    ⟨fun z => z.val.2,continuous_subtype_val.snd⟩
    (fun z => (H.apply_zero _).trans z.property.symm)

theorem lifted_proj (t : I) (z : domain g u) : g (lifted hg H (t,z)) = H (t,z.val.1) :=
  congrFun (hg.liftHomotopy_lifts ..) (t,z)

theorem lifted_zero (z : domain g u) : lifted hg H (0,z) = z.val.2 :=
  hg.liftHomotopy_zero ..

def finish : C(domain g u,domain g v) :=
  ⟨fun z => ⟨(z.val.1,lifted hg H (1,z)),(lifted_proj hg H _ _).trans (H.apply_one _)⟩,
    (continuous_subtype_val.fst.prodMk ((lifted hg H).continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩

theorem undo (z : domain g u) : finish hg H.symm (finish hg H z) = z := by
  let a := finish hg H z
  have he : (fun t : I => lifted hg H.symm (t,a)) =
      (fun t : I => lifted hg H (σ t,z)) := by
    refine hg.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 ?_
    · funext t
      exact (lifted_proj hg H.symm t a).trans (lifted_proj hg H (σ t) z).symm
    · rw [lifted_zero,unitInterval.symm_zero]
      rfl
  refine Subtype.ext (Prod.ext rfl ?_)
  exact (congrFun he 1).trans (by rw [unitInterval.symm_one,lifted_zero])

def move : domain g u ≃ₜ domain g v where
  toFun := finish hg H
  invFun := finish hg H.symm
  left_inv := undo hg H
  right_inv := by
    intro z
    have e := undo hg H.symm z
    rwa [ContinuousMap.Homotopy.symm_symm] at e
  continuous_toFun := (finish hg H).continuous
  continuous_invFun := (finish hg H.symm).continuous

end Motion

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
