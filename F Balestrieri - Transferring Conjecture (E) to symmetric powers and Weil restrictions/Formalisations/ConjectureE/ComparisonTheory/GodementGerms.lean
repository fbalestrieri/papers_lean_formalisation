import ConjectureE.ComparisonTheory.GodementLocal

/-! # Germs of global data and kernels of local morphisms -/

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
variable {M : Type u} [AddCommGroup M] {N : Type v} [AddCommGroup N]

/-- A germ vanishes near every point where it vanishes. -/
def OpenKernel (P : X → AddSubgroup M) : Prop :=
  ∀ x : X, ∀ u ∈ P x, ∀ᶠ y in 𝓝 x, u ∈ P y

variable {P : X → AddSubgroup M} {Q : Y → AddSubgroup N}

abbrev atPoint (P : X → AddSubgroup M) (x : X) := QuotientAddGroup.mk' (P x)

/-- A sheaf whose germs are represented by members of a fixed group. -/
def germs (h : OpenKernel P) : System X where
  G x := AddCommGrpCat.of (M ⧸ P x)
  regular x :=
    { carrier := {s | ∃ u : M, ∀ᶠ y in 𝓝 x, atPoint P y u = s y}
      zero_mem' := ⟨0,Eventually.of_forall fun y => map_zero (atPoint P y)⟩
      add_mem' := by
        rintro s t ⟨u,hu⟩ ⟨v,hv⟩
        refine ⟨u+v,?_⟩
        filter_upwards [hu,hv] with y hy hz
        exact (map_add (atPoint P y) u v).trans (congrArg₂ (·+·) hy hz)
      neg_mem' := by
        rintro s ⟨u,hu⟩
        refine ⟨-u,?_⟩
        filter_upwards [hu] with y hy
        exact (map_neg (atPoint P y) u).trans (congrArg Neg.neg hy) }
  local_mem := by
    rintro x s t ⟨u,hu⟩ ht
    exact ⟨u,hu.mp (ht.mono fun _ hy hz => hz.trans hy)⟩
  near := by
    rintro x s ⟨u,hu⟩
    filter_upwards [eventually_eventually_nhds.mpr hu] with y hy using ⟨u,hy⟩
  vanish := by
    rintro x s ⟨u,hu⟩ hs
    have e : u ∈ P x := (QuotientAddGroup.eq_zero_iff u).mp (hu.self_of_nhds.trans hs)
    filter_upwards [hu,h x u e] with y hy hz using hy.symm.trans ((QuotientAddGroup.eq_zero_iff u).mpr hz)
  through x v := by
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (P x) v
    exact ⟨fun y => atPoint P y u,⟨u,Eventually.of_forall fun _ => rfl⟩,rfl⟩

def takeGerms (h : OpenKernel P) : M →+ (germs h).sections where
  toFun s := ⟨fun x => atPoint P x s,fun _ => ⟨s,Eventually.of_forall fun _ => rfl⟩⟩
  map_zero' := Subtype.ext (funext fun x => map_zero (atPoint P x))
  map_add' s t := Subtype.ext (funext fun x => map_add (atPoint P x) s t)

def germMap (h : OpenKernel P) (k : OpenKernel Q) (hf : Continuous f) (φ : M →+ N)
    (e : ∀ y, ∀ s ∈ P (f y), φ s ∈ Q y) : Hom (germs h) (germs k) f where
  app y := QuotientAddGroup.map (P (f y)) (Q y) φ (e y)
  reg := by
    rintro y s ⟨u,hu⟩
    refine ⟨φ u,?_⟩
    filter_upwards [(hf.continuousAt (x := y)).eventually hu] with z hz
    rw [← hz]
    rfl

variable (d : Hom A B id)

def Ker : System X where
  G x := AddCommGrpCat.of (d.app x).ker
  regular x :=
    { carrier := {s | (fun y => (s y).val) ∈ A.regular x}
      zero_mem' := (A.regular x).zero_mem
      add_mem' := fun {s t} hs ht =>
        (A.regular x).add_mem (x := fun y => (s y).val) (y := fun y => (t y).val) hs ht
      neg_mem' := fun {s} hs => (A.regular x).neg_mem (x := fun y => (s y).val) hs }
  local_mem := by
    intro x s t hs h
    apply A.local_mem x (s := fun y => (s y).val) hs
    filter_upwards [h] with y hy using congrArg Subtype.val hy
  near x s h := A.near x (s := fun y => (s y).val) h
  vanish := by
    intro x s hs h
    filter_upwards [A.vanish x (s := fun y => (s y).val) hs (congrArg Subtype.val h)]
      with y hy using Subtype.ext hy
  through x v := by
    classical
    obtain ⟨s,hs,he⟩ := A.through x v.val
    have h : ∀ᶠ y in 𝓝 x, s y ∈ (d.app y).ker :=
      B.vanish x (d.reg x hs) ((congrArg (d.app x) he).trans v.property)
    let t : ∀ y, (d.app y).ker := fun y => if hy : s y ∈ (d.app y).ker then ⟨s y,hy⟩ else 0
    have ht : ∀ᶠ y in 𝓝 x, s y = (t y).val := by
      filter_upwards [h] with y hy
      simp only [t,dif_pos hy]
    exact ⟨t,A.local_mem x hs ht,Subtype.ext (ht.self_of_nhds.symm.trans he)⟩

def incl : Hom (Ker d) A id where
  app x := (d.app x).ker.subtype
  reg _ _ h := h

theorem incl_inj (x : X) : Function.Injective ((incl d).app x) := Subtype.val_injective

def intoKer {f : X → Y} (F : Hom A' A f) (h : ∀ y, ∀ v, d.app y (F.app y v) = 0) :
    Hom A' (Ker d) f where
  app y := (F.app y).codRestrict _ (h y)
  reg y _ hs := F.reg y hs

end System

end Godement

end
end ConjectureE.GeometricCohomology
