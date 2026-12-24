import ConjectureE.GeometricCohomology.AdjoinSection
import Mathlib.Algebra.Category.ModuleCat.Limits

/-! # Injectivity from interpolation of local germs -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Extension

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}
    {F G H : X.Sheaf (ModuleCat.{0} K)} {x : X} {V W : Opens X}

variable {E : Graph G H}

variable (h : Maximal Valid E) (hi : Interpolates H)

def extend (V : Opens X) : sections G V →ₗ[K] sections H V where
  toFun s := (extends_sections h hi s).choose
  map_add' s t := by
    apply section_ext H V
    intro x hx
    apply h.1.unique ((extends_sections h hi (s+t)).choose_spec x hx)
    change (germ G hx (s+t),germ H hx (_+_)) ∈ E x
    rw [map_add,map_add]
    exact (E x).add_mem ((extends_sections h hi s).choose_spec x hx)
      ((extends_sections h hi t).choose_spec x hx)
  map_smul' a s := by
    apply section_ext H V
    intro x hx
    apply h.1.unique ((extends_sections h hi (a • s)).choose_spec x hx)
    change (germ G hx (a • s),germ H hx (a • _)) ∈ E x
    rw [map_smul,map_smul]
    exact (E x).smul_mem a ((extends_sections h hi s).choose_spec x hx)

theorem graph_extend (s : sections G V) (hx : x ∈ V) :
    (germ G hx s,germ H hx (extend h hi V s)) ∈ E x :=
  (extends_sections h hi s).choose_spec x hx

def morphism : G ⟶ H where
  hom :=
    { app := fun V => ModuleCat.ofHom (extend h hi V.unop)
      naturality := by
        intro V W i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        apply section_ext H W.unop
        intro x hx
        have hg := graph_extend h hi (res G i.unop.le s) hx
        rw [germ_res] at hg
        apply h.1.unique hg
        change (germ G (i.unop.le hx) s,germ H hx (res H i.unop.le (extend h hi V.unop s))) ∈ E x
        rw [germ_res]
        exact graph_extend h hi s (i.unop.le hx) }

end Node.Extension

end
end ConjectureE.GeometricCohomology
