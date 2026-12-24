import ConjectureE.GeometricCohomology.Godement

/-! # Exactness of discontinuous sections and their quotient -/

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
theorem Hom.reflect {i : Hom A B id} (hi : ∀ x, Function.Injective (i.app x))
    (x : X) {s : A.Raw} (hs : i.raw s ∈ B.regular x) : s ∈ A.regular x := by
  obtain ⟨t,ht,he⟩ := A.through x (s x)
  refine A.local_mem x ht ?_
  filter_upwards [agree x (i.reg x ht) hs (congrArg (i.app x) he)] with y hy using hi y hy

theorem Hom.raw_inj {i : Hom A B id} (hi : ∀ x, Function.Injective (i.app x)) :
    Function.Injective i.raw :=
  fun _ _ h => funext fun x => hi x (congrFun h x)

theorem Hom.global_inj {i : Hom A B id} (hi : ∀ x, Function.Injective (i.app x)) :
    Function.Injective i.global :=
  fun _ _ h => Subtype.ext (Hom.raw_inj hi (congrArg Subtype.val h))

theorem Hom.raw_surj {p : Hom B C id} (hp : ∀ x, Function.Surjective (p.app x)) :
    Function.Surjective p.raw := by
  intro t
  choose s hs using fun x => hp x (t x)
  exact ⟨s,funext hs⟩

theorem Hom.shift_inj {i : Hom A B id} (hi : ∀ x, Function.Injective (i.app x)) (x : X) :
    Function.Injective ((i.shift continuous_id).app x) := by
  intro s t e
  rw [← sub_eq_zero,← map_sub] at e
  apply sub_eq_zero.mp
  generalize s - t = u at *
  obtain ⟨v,rfl⟩ := A.residue_surjective x u
  exact (residue_zero x v).mpr (Hom.reflect hi x ((residue_zero x (i.raw v)).mp e))

theorem Hom.shift_surj {p : Hom B C id} (hp : ∀ x, Function.Surjective (p.app x)) (x : X) :
    Function.Surjective ((p.shift continuous_id).app x) := by
  intro s
  obtain ⟨u,rfl⟩ := C.residue_surjective x s
  obtain ⟨v,rfl⟩ := Hom.raw_surj hp u
  exact ⟨B.residue x v,rfl⟩

/-- Short exactness, checked on stalks. -/
structure Exact (i : Hom A B id) (p : Hom B C id) : Prop where
  inj (x : X) : Function.Injective (i.app x)
  ker (x : X) (s : B.G x) : p.app x s = 0 ↔ ∃ t, i.app x t = s
  surj (x : X) : Function.Surjective (p.app x)

variable {i : Hom A B id} {p : Hom B C id}

namespace Exact

theorem raw (h : Exact i p) (s : B.Raw) : p.raw s = 0 ↔ ∃ t, i.raw t = s := by
  constructor
  · intro hs
    choose t ht using fun x => (h.ker x (s x)).mp (congrFun hs x)
    exact ⟨t,funext ht⟩
  · rintro ⟨t,rfl⟩
    exact funext fun x => (h.ker x _).mpr ⟨t x,rfl⟩

theorem zero (h : Exact i p) (s : A.Raw) : p.raw (i.raw s) = 0 :=
  (h.raw _).mpr ⟨s,rfl⟩

theorem global (h : Exact i p) (s : B.sections) :
    p.global s = 0 ↔ ∃ t, i.global t = s := by
  constructor
  · intro hs
    obtain ⟨t,ht⟩ := (h.raw s.val).mp (congrArg Subtype.val hs)
    have ht' : t ∈ A.sections := fun x => Hom.reflect h.inj x (ht.symm ▸ s.property x)
    exact ⟨⟨t,ht'⟩,Subtype.ext ht⟩
  · rintro ⟨t,rfl⟩
    exact Subtype.ext (h.zero t.val)

theorem shift (h : Exact i p) : Exact (i.shift continuous_id) (p.shift continuous_id) where
  inj := Hom.shift_inj h.inj
  surj := Hom.shift_surj h.surj
  ker := by
    intro x s
    constructor
    · obtain ⟨u,rfl⟩ := B.residue_surjective x s
      intro hu
      have hu' := (residue_zero x (p.raw u)).mp hu
      obtain ⟨b,hb⟩ := h.surj x (p.raw u x)
      obtain ⟨v,hv,he⟩ := B.through x b
      have e : ∀ᶠ y in 𝓝 x, p.raw v y = p.raw u y :=
        agree x (p.reg x hv) hu' ((congrArg (p.app x) he).trans hb)
      classical
      have he' : ∀ y, ∃ t, p.raw v y = p.raw u y → i.app y t = (u-v) y := by
        intro y
        by_cases hy : p.raw v y = p.raw u y
        · have hz : p.app y ((u-v) y) = 0 := by
            change p.raw (u-v) y = 0
            rw [map_sub,Pi.sub_apply,hy,sub_self]
          obtain ⟨t,ht⟩ := (h.ker y _).mp hz
          exact ⟨t,fun _ => ht⟩
        · exact ⟨0,fun h => (hy h).elim⟩
      choose t ht using he'
      refine ⟨A.residue x t,?_⟩
      change B.residue x (i.raw t) = B.residue x u
      rw [eq_comm,← sub_eq_zero,← map_sub,residue_zero]
      apply B.local_mem x hv
      filter_upwards [e] with y hy
      rw [Pi.sub_apply,show i.raw t y = u y - v y from ht y hy,sub_sub_cancel]
    · rintro ⟨t,rfl⟩
      obtain ⟨v,rfl⟩ := A.residue_surjective x t
      change C.residue x (p.raw (i.raw v)) = 0
      rw [h.zero,map_zero]

end Exact

end System

end Godement

end
end ConjectureE.GeometricCohomology
