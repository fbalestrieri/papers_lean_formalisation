import ConjectureE.GeometricCohomology.OpenGraph
import ConjectureE.ProjectiveSpace.PolynomialCharts

/-! # Standard affine charts on the projective parameter space -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

local notation "Rng" => MvPolynomial (Fin r) k

local notation "Base" => Proj (projGrading k r)
variable (k) (l : Fin (r+1))

def parameterIndices : Fin r ≃ Other l := Equiv.ofBijective
    (fun s => ⟨l.succAbove s,l.succAbove_ne s⟩) (by
      constructor
      · exact fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h)
      · intro t
        obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq t.property
        exact ⟨s,Subtype.ext hs⟩)

def coordinates (v : Fin r → A) : Fin (r+1) → A :=
  l.insertNth (α := fun _ => A) 1 v

@[simp] theorem coordinates_self (v : Fin r → A) : coordinates l v l = 1 :=
  Fin.insertNth_apply_same ..

@[simp] theorem coordinates_other (v : Fin r → A) (s : Fin r) :
    coordinates l v (l.succAbove s) = v s :=
  Fin.insertNth_apply_succAbove ..

def parameterChart : Spec (.of Rng) ⟶ Base :=
  affinePoint C (coordinates l MvPolynomial.X) l (coordinates_self ..)

theorem parameterChart_over :
    parameterChart k l ≫ projectiveStructure k r = ground (Fin r) k := by
  rw [parameterChart,affinePoint_over,ground,algebraMap_eq]

theorem parameterChart_point (c : k →+* A) (v : Fin r → A) :
    sp (eval₂Hom c v) ≫ parameterChart k l = affinePoint c (coordinates l v) l (coordinates_self ..) := by
  have hc : (eval₂Hom c v).comp C = c := RingHom.ext fun _ => eval₂Hom_C ..
  have he : (eval₂Hom c v) ∘ coordinates l MvPolynomial.X = coordinates l v := by
    funext j
    refine Fin.succAboveCases l ?_ (fun _ => ?_) j
    · simp
    · simp
  simp only [parameterChart,sp,affinePoint_natural,hc,he]

abbrev reindexChart : Spec (.of Rng) ⟶ Spec (.of (MvPolynomial (Other l) k)) :=
  Spec.map (renameEquiv k (parameterIndices l).symm).toRingEquiv.toCommRingCatIso.hom

instance reindexChart_iso : IsIso (reindexChart k l) := by
  unfold reindexChart
  infer_instance

theorem parameterChart_eq :
    parameterChart k l = reindexChart k l ≫ polynomialChart l k := by
  let c : k →+* Rng := C
  let v : Other l → Rng := MvPolynomial.X ∘ (parameterIndices l).symm
  have e : reindexChart k l = Infinitesimal.spec (eval₂Hom c v) := by
    change Infinitesimal.spec (renameEquiv k (parameterIndices l).symm).toRingEquiv.toRingHom = _
    apply congrArg Infinitesimal.spec
    apply MvPolynomial.ringHom_ext
    · intro a; change renameEquiv _ _ (C a) = _
      rw [renameEquiv_apply,rename_C,eval₂Hom_C]
    · intro a; change renameEquiv _ _ (MvPolynomial.X a) = _
      simp [v]
  have h : insertOne l v = coordinates l MvPolynomial.X := by
    funext j
    refine Fin.succAboveCases l ?_ (fun s => ?_) j
    · simp
    · rw [coordinates_other]
      change insertOne l v ((parameterIndices l) s).val = _
      rw [insertOne_other]
      simp [v]
  rw [e,polynomialChart_point]
  simp only [parameterChart,h,c]

instance parameterChart_open : IsOpenImmersion (parameterChart k l) := by
  rw [parameterChart_eq]
  infer_instance

theorem parameter_cover (s : Base) : ∃ l, s ∈ Set.range (parameterChart (r := r) k l) := by
  obtain ⟨l,z,hz⟩ := (standardCover k r).exists_eq s
  change chartMap k l z = s at hz
  let a := reindexChart k l ≫ Infinitesimal.spec (dehomogenize l k)
  have he : parameterChart k l = a ≫ chartMap k l := by
    rw [parameterChart_eq,polynomialChart_eq,show a = _ from rfl,Category.assoc]
  obtain ⟨t,ht⟩ := a.surjective z
  exact ⟨l,t,by rw [he,Scheme.Hom.comp_apply,ht,hz]⟩

end
end ConjectureE.GeometricCohomology
