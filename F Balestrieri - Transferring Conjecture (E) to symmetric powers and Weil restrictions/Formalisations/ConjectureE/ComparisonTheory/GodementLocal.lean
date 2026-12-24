import ConjectureE.ComparisonTheory.GodementFine
import Mathlib.Topology.IsLocalHomeomorph

/-! # Local homeomorphisms and constant coefficients -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

universe u v w
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace System

variable {A B C : System.{u} X} {A' B' C' : System.{v} Y}
    {f : Y → X} {g : Z → Y}
theorem Hom.local_lift (F : Hom A A' f) (hf : IsLocalHomeomorph f)
    (h : ∀ y, Function.Surjective (F.app y)) (y : Y) (s : A'.Raw) :
    ∃ t, ∀ᶠ z in 𝓝 y, F.raw t z = s z := by
  obtain ⟨e,he,hf'⟩ := hf y
  have hi : Set.InjOn f e.source := hf'.symm ▸ e.injOn
  choose v hv using fun z => h z (s z)
  have ex (x : X) : ∃ t : A.G x, ∀ z ∈ e.source, ∀ h : f z = x, h ▸ v z = t := by
    by_cases hx : x ∈ f '' e.source
    · obtain ⟨z,hz,rfl⟩ := hx
      refine ⟨v z,fun w hw h => ?_⟩
      obtain rfl := hi hw hz h
      rfl
    · exact ⟨0,fun z hz h => (hx ⟨z,hz,h⟩).elim⟩
  choose t ht using ex
  refine ⟨t,?_⟩
  filter_upwards [e.open_source.mem_nhds he] with z hz
  change F.app z (t (f z)) = s z
  exact (congrArg (F.app z) (ht (f z) z hz rfl).symm).trans (hv z)

theorem Hom.local_reflect (F : Hom A A' f) (hf : IsOpenMap f)
    (h : ∀ y, Function.Injective (F.app y)) (y : Y) (s : A.Raw)
    (hs : F.raw s ∈ A'.regular y) : s ∈ A.regular (f y) := by
  obtain ⟨t,ht,he⟩ := A.through (f y) (s (f y))
  have eq := agree y (F.reg y ht) hs (congrArg (F.app y) he)
  apply A.local_mem (f y) ht
  filter_upwards [hf.image_mem_nhds eq] with x hx
  obtain ⟨z,hz,rfl⟩ := hx
  exact h z hz

theorem Hom.local_shift (F : Hom A A' f) (hf : IsLocalHomeomorph f)
    (h : ∀ y, Function.Bijective (F.app y)) (y : Y) :
    Function.Bijective ((F.shift hf.continuous).app y) := by
  constructor
  · intro s t e
    rw [← sub_eq_zero,← map_sub] at e
    apply sub_eq_zero.mp
    generalize s - t = u at *
    obtain ⟨v,rfl⟩ := A.residue_surjective (f y) u
    exact (residue_zero (f y) v).mpr
      (F.local_reflect hf.isOpenMap (fun z => (h z).injective) y v ((residue_zero y _).mp e))
  · intro s
    obtain ⟨u,rfl⟩ := A'.residue_surjective y s
    obtain ⟨t,ht⟩ := F.local_lift hf (fun z => (h z).surjective) y u
    refine ⟨A.residue (f y) t,?_⟩
    change A'.residue y (F.raw t) = A'.residue y u
    rw [← sub_eq_zero,← map_sub,residue_zero]
    apply A'.local_mem y (A'.regular y).zero_mem
    filter_upwards [ht] with z hz using (sub_eq_zero.mpr hz).symm

theorem Hom.local_iter (F : Hom A A' f) (hf : IsLocalHomeomorph f)
    (h : ∀ y, Function.Bijective (F.app y)) (n : ℕ) (y : Y) :
    Function.Bijective ((F.iter hf.continuous n).app y) := by
  induction n generalizing y with
  | zero => exact h y
  | succ n ih => exact (F.iter hf.continuous n).local_shift hf ih y

variable (X) (K : Type) [AddCommGroup K]

/-- Constant coefficients. Regular families are locally constant. -/
def constant : System X where
  G _ := AddCommGrpCat.of K
  regular x :=
    { carrier := {s | ∀ᶠ y in 𝓝 x, s y = s x}
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := by
        intro s t h g
        filter_upwards [h,g] with y hy gy using congrArg₂ (·+·) hy gy
      neg_mem' := by
        intro s h
        filter_upwards [h] with y hy using congrArg Neg.neg hy }
  local_mem := by
    intro x s t hs h
    filter_upwards [hs,h] with y hy gy using gy.symm.trans (hy.trans h.self_of_nhds)
  near := by
    intro x s hs
    filter_upwards [eventually_eventually_nhds.mpr hs] with y hy
    filter_upwards [hy] with z hz using hz.trans hy.self_of_nhds.symm
  vanish := by
    intro x s hs h
    filter_upwards [hs] with y hy using hy.trans h
  through x v := ⟨fun _ => v,Eventually.of_forall fun _ => rfl,rfl⟩

variable {X K} {L : Type} [AddCommGroup L]

def constantMap (hf : Continuous f) (φ : K →+ L) :
    Hom (constant X K) (constant Y L) f where
  app _ := φ
  reg := by
    intro y s hs
    filter_upwards [hf.continuousAt.eventually hs] with z hz using congrArg φ hz

theorem constant_local (hf : IsLocalHomeomorph f) (n : ℕ) (y : Y) :
    Function.Bijective (((constantMap hf.continuous (AddMonoidHom.id K)).iter
      hf.continuous n).app y) :=
  Hom.local_iter _ hf (fun _ => Function.bijective_id) _ _

end System

end Godement

end
end ConjectureE.GeometricCohomology
