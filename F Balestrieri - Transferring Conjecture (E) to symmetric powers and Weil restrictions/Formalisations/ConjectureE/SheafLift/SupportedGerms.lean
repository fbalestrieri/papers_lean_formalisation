import ConjectureE.SheafLift.LocalUnits
import ConjectureE.Projection.FactorialStalks

/-! # Sections vanishing on a dense étale open -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Support
open Infinitesimal UnitChart
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {U V W T : X.Etale} {A B : Ab X}

/-- The subgroup of sections vanishing generically on every component.
The definition by refinements makes stability under restriction automatic. -/
def supported (A : Ab X) (U : X.Etale) : AddSubgroup (Sec A U) where
  carrier := {x | ∀ (T : X.Etale) (i : T ⟶ U), Nonempty T.left →
    ∃ (V : X.Etale) (j : V ⟶ T), Nonempty V.left ∧ res A (j ≫ i) x = 0}
  zero_mem' := fun T _ hT => ⟨T,𝟙 _,hT,map_zero _⟩
  add_mem' := by
    intro x y hx hy T i hT
    obtain ⟨V,j,hV,hj⟩ := hx T i hT
    obtain ⟨W,l,hW,hl⟩ := hy V (j ≫ i) hV
    refine ⟨W,l ≫ j,hW,?_⟩
    rw [Category.assoc,map_add,hl,← res_comp,hj,map_zero,zero_add]
  neg_mem' := by
    intro x hx T i hT
    obtain ⟨V,j,hV,hj⟩ := hx T i hT
    exact ⟨V,j,hV,by rw [map_neg,hj,neg_zero]⟩

abbrev Germ (A : Ab X) (U : X.Etale) := Sec A U ⧸ supported A U
abbrev gen (A : Ab X) (U : X.Etale) : Sec A U →+ Germ A U :=
  QuotientAddGroup.mk' (supported A U)

theorem gen_zero {x : Sec A U} : gen A U x = 0 ↔ x ∈ supported A U :=
  QuotientAddGroup.eq_zero_iff _

theorem gen_refine {x : Sec A U} (h : gen A U x = 0)
    (i : T ⟶ U) [Nonempty T.left] :
    ∃ (V : X.Etale) (j : V ⟶ T), Nonempty V.left ∧ res A (j ≫ i) x = 0 :=
  gen_zero.mp h T i inferInstance

def restrict (A : Ab X) (i : V ⟶ U) : Germ A U →+ Germ A V :=
  QuotientAddGroup.map _ _ (res A i) (by
    intro x hx T j hT
    obtain ⟨W,l,hW,he⟩ := hx T (j ≫ i) hT
    exact ⟨W,l,hW,by rw [res_comp,Category.assoc,he]⟩)

theorem gen_res (i : V ⟶ U) (x : Sec A U) :
    gen A V (res A i x) = restrict A i (gen A U x) := rfl

theorem nonempty_pair [IrreducibleSpace U.left] [Nonempty V.left] [Nonempty T.left]
    (i : V ⟶ U) (j : T ⟶ U) : Nonempty (pullback i j).left := by
  haveI := etale_arrow i
  haveI := etale_arrow j
  obtain ⟨_,⟨x,rfl⟩,y,e⟩ := (i.left.isOpenMap.isOpen_range.dense (Set.range_nonempty i.left)).inter_open_nonempty _ j.left.isOpenMap.isOpen_range (Set.range_nonempty j.left)
  obtain ⟨z,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := i.left) (g := j.left) y x e
  exact ⟨(left_square i j).isoPullback.inv z⟩

theorem gen_of_nonempty [IrreducibleSpace U.left] [Nonempty V.left] (i : V ⟶ U)
    {x : Sec A U} (h : res A i x = 0) : gen A U x = 0 := by
  apply gen_zero.mpr
  intro T j hT
  exact ⟨_,pullback.snd i j,nonempty_pair i j,by
    rw [← pullback.condition,← res_comp,h,map_zero]⟩

theorem gen_eq_of_nonempty [IrreducibleSpace U.left] [Nonempty V.left] (i : V ⟶ U)
    {x y : Sec A U} (h : res A i x = res A i y) : gen A U x = gen A U y := by
  rw [← sub_eq_zero,← map_sub]
  exact gen_of_nonempty i (by rw [map_sub,h,sub_self])

theorem gen_locally {ι : Type*} {V : ι → X.Etale} (f : ∀ i, V i ⟶ U)
    (h : Covers f) {x : Sec A U}
    (e : ∀ i, gen A _ (res A (f i) x) = 0) : gen A U x = 0 := by
  apply gen_zero.mpr
  intro T a hT
  obtain ⟨t⟩ := hT
  obtain ⟨i,y,hy⟩ := h (a.left t)
  obtain ⟨z,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := (f i).left) (g := a.left) y t hy
  haveI : Nonempty (pullback (f i) a).left := ⟨(left_square _ _).isoPullback.inv z⟩
  obtain ⟨R,j,hR,hj⟩ := gen_refine (e i) (pullback.fst (f i) a)
  refine ⟨R,j ≫ pullback.snd _ _,hR,?_⟩
  rw [res_comp,Category.assoc,pullback.condition,← Category.assoc] at hj
  exact hj

theorem app_injective [IsIntegral U.left] [Nonempty V.left] (f : V ⟶ U) :
    Function.Injective f.left.appTop.hom := by
  obtain ⟨x⟩ := ‹Nonempty V.left›
  haveI := etale_arrow f
  letI := (f.left.stalkMap x).hom.toAlgebra
  have hf : (f.left.stalkMap x).hom.FaithfullyFlat :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f.left x) (f.left.toLRSHom.prop x)
  intro a b he
  apply germ_injective_of_isIntegral U.left (f.left x) (Set.mem_univ _)
  apply hf.injective
  change (f.left.stalkMap x) _ = (f.left.stalkMap x) _
  rw [Scheme.Hom.germ_stalkMap_apply,Scheme.Hom.germ_stalkMap_apply]
  exact congrArg (fun z => (V.left.presheaf.germ ⊤ x (Set.mem_univ _)) z) he

theorem app_etale [IsAffine U.left] [IsAffine V.left] (f : V ⟶ U) :
    f.left.appTop.hom.Etale := by
  haveI := etale_arrow f
  simpa [Scheme.Hom.appLE] using
    Etale.etale_appLE f.left (isAffineOpen_top _) (isAffineOpen_top _) le_rfl

theorem mono_test (i : V ⟶ U) [Mono i.left] : Mono i := by
  constructor
  intro T a b e
  apply MorphismProperty.Over.Hom.ext
  exact (cancel_mono i.left).mp (congrArg (fun j => j.left) e)

theorem extend_mid (i : V ⟶ U) [IsOpenImmersion i.left] (x : Sec (mid A) V) :
    ∃ y : Sec (mid A) U, res _ i y = x := by
  haveI := mono_test i
  haveI := injective_underlying (mid A)
  exact extend (I := (mid A).obj) i x
end
end ConjectureE.SheafLift.Support
