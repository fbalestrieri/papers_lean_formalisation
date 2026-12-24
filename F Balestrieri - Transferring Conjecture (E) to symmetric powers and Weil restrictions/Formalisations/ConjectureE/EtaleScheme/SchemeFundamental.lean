import ConjectureE.EtaleScheme.SchemeFibre

/-! # Open subgroups of the étale fundamental group of a scheme -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureE.EtaleScheme
open Infinitesimal CategoryTheory.PreGaloisCategory
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {U : Scheme.{0}} {Ω E : Type} [Field Ω] [Field E]

def fibreFunctor (η : Spec (.of Ω) ⟶ U) : Cover U ⥤ FintypeCat.{0} where
  obj C := FintypeCat.of (Points C η)
  map {_ _} f := FintypeCat.homMk (mapPoint f)
  map_id _ := FintypeCat.hom_ext _ _ fun _ => Subtype.ext (Category.comp_id _)
  map_comp _ _ := FintypeCat.hom_ext _ _ fun _ => Subtype.ext (Category.assoc _ _ _).symm

/-- Natural automorphisms of the functor of lifts to finite étale covers,
with the topology induced by its finite permutation actions. -/
abbrev Fundamental (η : Spec (.of Ω) ⟶ U) := Aut (fibreFunctor η)

variable {η : Spec (.of Ω) ⟶ U} {θ : Spec (.of E) ⟶ U}

def transport (T : fibreFunctor η ≅ fibreFunctor θ) (C : Cover U) :
    Points C η ≃ Points C θ := FintypeCat.equivEquivIso.symm (T.app C)

def onFibre (C : Cover U) : Fundamental η →* Equiv.Perm (Points C η) where
  toFun g := transport g C
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

theorem onFibre_naturality {C D : Cover U} (f : C ⟶ D) (x : Points C η) (g : Fundamental η) :
    onFibre D g (mapPoint f x) = mapPoint f (onFibre C g x) :=
  ConcreteCategory.congr_hom (g.hom.naturality f) x

theorem pair (C D : Cover U) (x : Points C η) (y : Points D η) :
    ∃ (T : Cover U) (z : Points T η) (f : T ⟶ C) (g : T ⟶ D),
      mapPoint f z = x ∧ mapPoint g z = y := by
  let T : Cover U := ⟨pullback C.p D.p, pullback.fst _ _ ≫ C.p⟩
  let h := x.property.trans y.property.symm
  let z : Points T η := ⟨pullback.lift x.val y.val h,by
    change _ ≫ pullback.fst _ _ ≫ C.p = _
    rw [pullback.lift_fst_assoc,x.property]⟩
  exact ⟨T,z,⟨pullback.fst _ _,rfl⟩,⟨pullback.snd _ _,pullback.condition.symm⟩,
    Subtype.ext (pullback.lift_fst _ _ h),Subtype.ext (pullback.lift_snd _ _ h)⟩

/-- The kernel of any discrete finite quotient is detected on a
finite collection of covers. This needs only the topology of Aut. -/
theorem finite_detection {V : Set (Fundamental η)} (h : IsOpen V) (h1 : 1 ∈ V) :
    ∃ I : Finset (Cover U), ∀ g : Fundamental η,
      (∀ C ∈ I, ∀ x : Points C η, onFibre C g x = x) → g ∈ V := by
  obtain ⟨W,hV,rfl⟩ := isOpen_induced_iff.mp h
  obtain ⟨I,w,hw,sub⟩ := isOpen_pi_iff.mp hV 1 h1
  refine ⟨I,fun g hg => sub fun C hC => ?_⟩
  have he : autEmbedding (fibreFunctor η) g C = 1 :=
    Iso.ext (FintypeCat.hom_ext _ _ fun x => hg C hC x)
  rw [he]
  exact (hw C hC).2

/-- A common pointed refinement detects any prescribed finite
collection of marked points. -/
theorem refine_points {J : Type*} (I : Finset J) (C : J → Cover U)
    (x : ∀ i, Points (C i) η) :
    ∃ (D : Cover U) (y : Points D η), ∀ g : Fundamental η, onFibre D g y = y →
      ∀ i ∈ I, onFibre (C i) g (x i) = x i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨⟨U,𝟙 U⟩,⟨η,Category.comp_id _⟩,fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert j I hj ih =>
    obtain ⟨D,y,hy⟩ := ih
    obtain ⟨T,z,f,k,ef,ek⟩ := pair (C j) D (x j) y
    refine ⟨T,z,fun g hg i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rw [← ef,onFibre_naturality,hg]
    exact hy g (by rw [← ek,onFibre_naturality,hg]) i hi

theorem pointed_detection {V : Set (Fundamental η)} (h : IsOpen V) (h1 : 1 ∈ V) :
    ∃ (D : Cover U) (y : Points D η), ∀ g : Fundamental η, onFibre D g y = y → g ∈ V := by
  classical
  obtain ⟨I,hI⟩ := finite_detection h h1
  let J := Σ C : I, Points C.val η
  letI : Fintype J := Fintype.ofFinite _
  obtain ⟨D,y,hy⟩ := refine_points (Finset.univ : Finset J) (fun j => j.1.val) (fun j => j.2)
  exact ⟨D,y,fun g hg => hI g (fun C hc x => hy g hg ⟨⟨C,hc⟩,x⟩ (Finset.mem_univ _))⟩

end
end ConjectureE.EtaleScheme
