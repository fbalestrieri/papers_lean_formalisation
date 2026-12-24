import ConjectureE.EtaleFibre.EtalePaths
import Mathlib.CategoryTheory.Galois.Topology

/-! # The étale fundamental group of an affine scheme -/

open CategoryTheory CategoryTheory.PreGaloisCategory
open scoped TensorProduct
namespace ConjectureE.EtaleFibre
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {A Ω E : Type} [CommRing A] [Field Ω] [Field E] [Algebra A Ω] [Algebra A E]

/-- Arrows have the orientation of the corresponding affine schemes. -/
instance : Category.{0} (Cover A) where
  Hom C D := D.B →ₐ[A] C.B
  id C := AlgHom.id A C.B
  comp f g := AlgHom.comp f g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def fibreFunctor (A Ω : Type) [CommRing A] [Field Ω] [Algebra A Ω] :
    Cover A ⥤ FintypeCat.{0} where
  obj C := FintypeCat.of (Points C Ω)
  map {_ _} f := FintypeCat.homMk (fun x => AlgHom.comp x f)
  map_id _ := FintypeCat.hom_ext _ _ fun _ => rfl
  map_comp _ _ := FintypeCat.hom_ext _ _ fun _ => rfl

/-- Natural automorphisms of the geometric fibre functor, with the
profinite topology provided by mathlib. -/
abbrev Fundamental (A Ω : Type) [CommRing A] [Field Ω] [Algebra A Ω] :=
  Aut (fibreFunctor A Ω)

def pathOfIso (e : fibreFunctor A Ω ≅ fibreFunctor A E) : Path A Ω E where
  transport C := FintypeCat.equivEquivIso.symm (e.app C)
  naturality C D f x :=
    ConcreteCategory.congr_hom (e.hom.naturality (show D ⟶ C from f)) x

def onFibre (C : Cover A) : Fundamental A Ω →* Equiv.Perm (Points C Ω) where
  toFun g := (pathOfIso g).transport C
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

theorem onFibre_naturality (C D : Cover A) (f : C.B →ₐ[A] D.B)
    (x : Points D Ω) (g : Fundamental A Ω) :
    onFibre C g (x.comp f) = (onFibre D g x).comp f :=
  (pathOfIso g).naturality _ _ _ _

/-- The kernel of any discrete finite quotient is detected on a
finite collection of covers. This needs only the topology of Aut. -/
theorem finite_detection {U : Set (Fundamental A Ω)} (h : IsOpen U) (h1 : 1 ∈ U) :
    ∃ I : Finset (Cover A), ∀ g : Fundamental A Ω,
      (∀ C ∈ I, ∀ x : Points C Ω, onFibre C g x = x) → g ∈ U := by
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp h
  obtain ⟨I,w,hw,sub⟩ := isOpen_pi_iff.mp hV 1 h1
  refine ⟨I,fun g hg => sub fun C hC => ?_⟩
  have he : autEmbedding (fibreFunctor A Ω) g C = 1 :=
    Iso.ext (FintypeCat.hom_ext _ _ fun x => hg C hC x)
  rw [he]
  exact (hw C hC).2

/-- A common pointed refinement detects any prescribed finite
collection of marked points. -/
theorem refine_points {J : Type*} (I : Finset J) (C : J → Cover A)
    (x : ∀ i, Points (C i) Ω) :
    ∃ (D : Cover A) (y : Points D Ω), ∀ g : Fundamental A Ω, onFibre D g y = y →
      ∀ i ∈ I, onFibre (C i) g (x i) = x i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨unitCover A,Algebra.ofId A Ω,fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert j I hj ih =>
    obtain ⟨D,y,hy⟩ := ih
    obtain ⟨T,z,f,k,ef,ek⟩ := pair (C j) D (x j) y
    refine ⟨T,z,fun g hg i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rw [← ef,onFibre_naturality,hg]
    exact hy g (by rw [← ek,onFibre_naturality,hg]) i hi

theorem pointed_detection {U : Set (Fundamental A Ω)} (h : IsOpen U) (h1 : 1 ∈ U) :
    ∃ (D : Cover A) (y : Points D Ω), ∀ g : Fundamental A Ω, onFibre D g y = y → g ∈ U := by
  classical
  obtain ⟨I,hI⟩ := finite_detection h h1
  let J := Σ C : I, Points C.val Ω
  letI : Fintype J := Fintype.ofFinite _
  obtain ⟨D,y,hy⟩ := refine_points (Finset.univ : Finset J) (fun j => j.1.val) (fun j => j.2)
  exact ⟨D,y,fun g hg => hI g (fun C hc x => hy g hg ⟨⟨C,hc⟩,x⟩ (Finset.mem_univ _))⟩

end
end ConjectureE.EtaleFibre
