import ConjectureE.SheafLift.ThreePrimitives
import ConjectureE.SheafLift.ThirdVanishing
import ConjectureE.SheafLift.GaloisLevels

/-! # Inflating three-cocycles to higher Galois levels -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] field_etale
variable {k : Type} [Field k] {E F L : Level k}
    {A B : Ab (space k)}

abbrev atField (A : Ab (space k)) (E : Level k) := Sec A (test k E)
abbrev higher (h : E ≤ F) := arrow (embedding h)

theorem lifts_after [NumberField k] (m : A ⟶ B) [Epi m] (z : atField B E) :
    ∃ (F : Level k) (h : E ≤ F) (y : atField A F),
      atTest m (test k F) y = res _ (higher h) z := by
  obtain ⟨D,_,_,_,_,_,_,_,x,hx⟩ := finite_lift m z
  let f : D →ₐ[E] AlgebraicClosure k := IsAlgClosed.lift
  obtain ⟨s,hs,h⟩ := NormalOpen.subalgebra_generators (f.restrictScalars k)
  haveI := hs.to_subtype
  haveI : IsGalois k (AlgebraicClosure k) := { }
  let F : Level k := E ⊔ FiniteGaloisIntermediateField.adjoin k s
  have he : E ≤ F := le_sup_left
  have ht : s ⊆ F.toIntermediateField :=
    (FiniteGaloisIntermediateField.subset_adjoin k s).trans
      (show (FiniteGaloisIntermediateField.adjoin k s).toIntermediateField ≤
        F.toIntermediateField from le_sup_right)
  let a : D →ₐ[k] F := (f.restrictScalars k).codRestrict F.toIntermediateField.toSubalgebra (h _ ht)
  letI : Algebra.Etale k D := separable_etale k D
  refine ⟨F,he,res _ (arrow a) x,?_⟩
  rw [natural,hx,res_comp,downTo,arrow_comp]
  have e : a.comp (incl k E D) = embedding he := AlgHom.ext fun t =>
    Subtype.ext (f.commutes t)
  rw [e]

theorem higher_comp (h : E ≤ F) (e : F ≤ L) :
    higher e ≫ higher h = higher (h.trans e) := by
  rw [higher,higher,arrow_comp]
  rfl

theorem res_higher (h : E ≤ F) (g : Gal(F/k)) (x : atField A E) :
    res A (onField k F g) (res A (higher h) x) =
      res A (higher h) (res A (onField k E (restrictGal h g)) x) := by
  rw [res_comp,res_comp,higher,onField,onField,arrow_comp,arrow_comp]
  exact congrArg (fun f => res A (arrow f) x)
    (AlgHom.ext (fun t => (restrictGal_apply h g t).symm))

def upOne (h : E ≤ F) (a : Gal(E/k) → atField A E) (g : Gal(F/k)) :=
  res A (higher h) (a (restrictGal h g))

def upTwo (h : E ≤ F) (b : Gal(E/k) → Gal(E/k) → atField A E) (g j : Gal(F/k)) :=
  res A (higher h) (b (restrictGal h g) (restrictGal h j))

def upThree (h : E ≤ F) (c : Gal(E/k) → Gal(E/k) → Gal(E/k) → atField A E)
    (g j l : Gal(F/k)) :=
  res A (higher h) (c (restrictGal h g) (restrictGal h j) (restrictGal h l))

theorem up_delta (h : E ≤ F) (b : Gal(E/k) → Gal(E/k) → atField A E)
    (g j l : Gal(F/k)) : delta (onField k F) (upTwo h b) g j l =
      upThree h (delta (onField k E) b) g j l := by
  simp only [delta,upTwo,upThree,map_sub,map_add,restrictGal_mul,res_higher]

theorem up_boundary (h : E ≤ F) (a : Gal(E/k) → atField A E)
    (g j : Gal(F/k)) : coboundary (onField k F) (upOne h a) g j =
      upTwo h (coboundary (onField k E) a) g j := by
  simp only [coboundary,upOne,upTwo,map_sub,map_add,restrictGal_mul,res_higher]

theorem restrict_comp (h : E ≤ F) (e : F ≤ L) (g : Gal(L/k)) :
    restrictGal h (restrictGal e g) = restrictGal (h.trans e) g := by
  apply AlgEquiv.ext
  intro x
  apply (embedding e).injective.comp (embedding h).injective
  change embedding e (embedding h (restrictGal h (restrictGal e g) x)) =
    embedding (h.trans e) (restrictGal (h.trans e) g x)
  rw [restrictGal_apply,restrictGal_apply,restrictGal_apply]
  rfl

theorem up_comp (h : E ≤ F) (e : F ≤ L)
    (c : Gal(E/k) → Gal(E/k) → Gal(E/k) → atField A E) :
    upThree e (upThree h c) = upThree (h.trans e) c := by
  funext g j l
  simp only [upThree,restrict_comp,res_comp,higher_comp]

end
end ConjectureE.SheafLift.Third
