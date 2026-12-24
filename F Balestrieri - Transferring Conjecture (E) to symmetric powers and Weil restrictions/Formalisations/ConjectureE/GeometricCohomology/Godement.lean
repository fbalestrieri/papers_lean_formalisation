import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Continuous

/-! # The discontinuous section resolution in terms of abelian stalks -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

universe u v w
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
/-- A sheaf described by its stalks and the families of germs locally represented by
sections. The stalks may be larger than the underlying topological space. -/
structure System (X : Type) [TopologicalSpace X] where
  G : X → AddCommGrpCat.{u}
  regular : X → AddSubgroup (∀ x, G x)
  local_mem (x) {s t : ∀ x, G x} : s ∈ regular x → (∀ᶠ y in 𝓝 x, s y = t y) → t ∈ regular x
  near (x) {s : ∀ x, G x} : s ∈ regular x → ∀ᶠ y in 𝓝 x, s ∈ regular y
  vanish (x) {s : ∀ x, G x} : s ∈ regular x → s x = 0 → ∀ᶠ y in 𝓝 x, s y = 0
  through (x) (v : G x) : ∃ s ∈ regular x, s x = v

namespace System

variable {A : System.{u} X} {B : System.{v} Y} {C : System.{w} Z}

abbrev Raw (A : System X) := ∀ x, A.G x

/-- Global sections, as families regular at every point. -/
def sections (A : System X) : AddSubgroup A.Raw where
  carrier := {s | ∀ x, s ∈ A.regular x}
  zero_mem' := fun x => (A.regular x).zero_mem
  add_mem' hu hv x := (A.regular x).add_mem (hu x) (hv x)
  neg_mem' hu x := (A.regular x).neg_mem (hu x)

theorem agree (x : X) {s t : A.Raw} (hs : s ∈ A.regular x) (ht : t ∈ A.regular x)
    (h : s x = t x) : ∀ᶠ y in 𝓝 x, s y = t y := by
  filter_upwards [A.vanish x ((A.regular x).sub_mem hs ht) (sub_eq_zero.mpr h)]
    with y hy using sub_eq_zero.mp hy

/-- Quotient of discontinuous sections by regular sections at a point. -/
abbrev residue (A : System X) (x : X) : A.Raw →+ (A.Raw ⧸ A.regular x) :=
  QuotientAddGroup.mk' _

theorem residue_zero (x : X) (s : A.Raw) : A.residue x s = 0 ↔ s ∈ A.regular x :=
  QuotientAddGroup.eq_zero_iff s

theorem residue_surjective (A : System X) (x : X) : Function.Surjective (A.residue x) :=
  QuotientAddGroup.mk'_surjective _

/-- The cokernel of the embedding in all discontinuous sections. -/
def shift (A : System X) : System X where
  G x := AddCommGrpCat.of (A.Raw ⧸ A.regular x)
  regular x :=
    { carrier := {s | ∃ u : A.Raw, ∀ᶠ y in 𝓝 x, A.residue y u = s y}
      zero_mem' := ⟨0,Eventually.of_forall fun y => map_zero (A.residue y)⟩
      add_mem' := by
        rintro s t ⟨u,hu⟩ ⟨v,hv⟩
        refine ⟨u+v,?_⟩
        filter_upwards [hu,hv] with y hy hz
        exact (map_add (A.residue y) u v).trans (congrArg₂ (·+·) hy hz)
      neg_mem' := by
        rintro s ⟨u,hu⟩
        refine ⟨-u,?_⟩
        filter_upwards [hu] with y hy
        exact (map_neg (A.residue y) u).trans (congrArg Neg.neg hy) }
  local_mem := by
    rintro x s t ⟨u,hu⟩ h
    exact ⟨u,hu.mp (h.mono fun _ hy hz => hz.trans hy)⟩
  near := by
    rintro x s ⟨u,hu⟩
    filter_upwards [eventually_eventually_nhds.mpr hu] with y hy using ⟨u,hy⟩
  vanish := by
    rintro x s ⟨u,hu⟩ h
    have e := (residue_zero x u).mp (hu.self_of_nhds.trans h)
    filter_upwards [hu,A.near x e] with y hy hz using hy.symm.trans ((residue_zero y u).mpr hz)
  through x v := by
    obtain ⟨u,rfl⟩ := A.residue_surjective x v
    exact ⟨fun y => A.residue y u,⟨u,Eventually.of_forall fun _ => rfl⟩,rfl⟩

/-- The Godement differential, written with codomain the local cycles. -/
def border (A : System X) : A.Raw →+ A.shift.sections where
  toFun s := ⟨fun x => A.residue x s,fun _ => ⟨s,Eventually.of_forall fun _ => rfl⟩⟩
  map_zero' := Subtype.ext (funext fun x => map_zero (A.residue x))
  map_add' s t := Subtype.ext (funext fun x => map_add (A.residue x) s t)

theorem border_zero (s : A.Raw) : A.border s = 0 ↔ s ∈ A.sections :=
  ⟨fun h x => (residue_zero x s).mp (congrFun (congrArg Subtype.val h) x),
    fun h => Subtype.ext (funext fun x => (residue_zero x s).mpr (h x))⟩

theorem local_border (s : A.shift.sections) (x : X) :
    ∃ t : A.Raw, ∀ᶠ y in 𝓝 x, (A.border t).val y = s.val y := s.property x
/-- A map of sheaves over a map of base spaces, expressed on stalks. -/
@[ext]
structure Hom (A : System.{u} X) (B : System.{v} Y) (f : Y → X) where
  app : ∀ y, A.G (f y) →+ B.G y
  reg (y : Y) {s : A.Raw} : s ∈ A.regular (f y) → (fun z => app z (s (f z))) ∈ B.regular y

namespace Hom

variable {f : Y → X} {g : Z → Y}

def identity (A : System X) : Hom A A id where
  app _ := AddMonoidHom.id _
  reg _ _ h := h

def thenMap (F : Hom A B f) (G : Hom B C g) : Hom A C (f ∘ g) where
  app z := (G.app z).comp (F.app (g z))
  reg z _ h := G.reg z (F.reg (g z) h)

def raw (F : Hom A B f) : A.Raw →+ B.Raw where
  toFun s y := F.app y (s (f y))
  map_zero' := funext fun y => map_zero (F.app y)
  map_add' s t := funext fun y => map_add (F.app y) (s (f y)) (t (f y))

def global (F : Hom A B f) : A.sections →+ B.sections where
  toFun s := ⟨F.raw s.val,fun y => F.reg y (s.property (f y))⟩
  map_zero' := Subtype.ext (map_zero F.raw)
  map_add' s t := Subtype.ext (map_add F.raw s.val t.val)

def shift (F : Hom A B f) (hf : Continuous f) : Hom A.shift B.shift f where
  app y := QuotientAddGroup.map (A.regular (f y)) (B.regular y) F.raw (fun _ h => F.reg y h)
  reg := by
    rintro y s ⟨u,hu⟩
    refine ⟨F.raw u,?_⟩
    filter_upwards [(hf.continuousAt (x := y)).eventually hu] with z hz
    rw [← hz]
    rfl

theorem border_comm (F : Hom A B f) (hf : Continuous f) (s : A.Raw) :
    (F.shift hf).global (A.border s) = B.border (F.raw s) := rfl

theorem shift_identity (A : System X) : (identity A).shift continuous_id = identity A.shift := by
  apply Hom.ext
  funext x
  apply AddMonoidHom.ext
  intro t
  obtain ⟨s,rfl⟩ := A.residue_surjective x t
  rfl

theorem shift_then (F : Hom A B f) (G : Hom B C g) (hf : Continuous f) (hg : Continuous g) :
    (F.thenMap G).shift (hf.comp hg) = (F.shift hf).thenMap (G.shift hg) := by
  apply Hom.ext
  funext z
  apply AddMonoidHom.ext
  intro t
  obtain ⟨s,rfl⟩ := A.residue_surjective (f (g z)) t
  rfl

end Hom

end System

end Godement

end
end ConjectureE.GeometricCohomology
