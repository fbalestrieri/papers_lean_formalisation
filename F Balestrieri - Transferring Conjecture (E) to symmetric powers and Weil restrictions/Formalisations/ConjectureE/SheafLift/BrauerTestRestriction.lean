import ConjectureE.SheafLift.BrauerTests

/-! # Extending a field embedding to a finite Galois diagram -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] inverse_additive inverse_left
variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E]

variable {L : Type} [Field L] [CharZero L]

theorem over_extension (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
    [IsGalois K E] (f : K →+* L) :
    ∃ (F : FiniteGaloisIntermediateField L (AlgebraicClosure L)) (i : E →+* F)
      (φ : Gal(F/L) →* Gal(E/K)),
        (∀ x, i (algebraMap K E x) = algebraMap L F (f x)) ∧ ∀ g x, i (φ g x) = g (i x) := by
  letI : Algebra K L := f.toAlgebra
  letI : Algebra K (AlgebraicClosure L) := Algebra.compHom _ f
  haveI : IsScalarTower K L (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : E →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  obtain ⟨s,hs,h⟩ := NormalOpen.subalgebra_generators j
  haveI := hs.to_subtype
  let F := FiniteGaloisIntermediateField.adjoin L s
  let i : E →ₐ[K] F := j.codRestrict (F.toIntermediateField.toSubalgebra.restrictScalars K)
    (h _ (FiniteGaloisIntermediateField.subset_adjoin L s))
  letI : Algebra E F := i.toRingHom.toAlgebra
  haveI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  let r : Gal(F/L) →* Gal(F/K) :=
    ⟨⟨fun g => g.restrictScalars K,rfl⟩,fun _ _ => rfl⟩
  let φ := (AlgEquiv.restrictNormalHom E).comp r
  exact ⟨F,i.toRingHom,φ,fun x => i.commutes x,fun g t => (r g).restrictNormal_commutes E t⟩

attribute [local instance] separable_etale

variable [Algebra k K] [FiniteDimensional k K] [Algebra k L] [FiniteDimensional k L]

omit [CharZero L] in
theorem br_res (a : K →ₐ[k] L) (x : Classes k K) :
    br k L (res _ (arrow a) x) = brauerPullback (spec a.toRingHom) (br k K x) := by
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨E,_,_,_,_,_,_,_,c,h⟩ := describes_exists x
  obtain ⟨F,i,φ,hi,e⟩ := over_extension E a.toRingHom
  haveI : FiniteDimensional k F := Module.Finite.trans L _
  let u : E →ₐ[k] F :=
    { __ := i
      commutes' := fun t => by
        change i _ = _
        rw [IsScalarTower.algebraMap_apply k K E,hi,IsScalarTower.algebraMap_apply k L F]
        exact congrArg (algebraMap L F) (a.commutes t) }
  have eq (g : Gal(F/L)) : arrow u ≫ act k (φ g) = act k g ≫ arrow u := by
    rw [act,act,arrow_comp,arrow_comp]
    exact congrArg arrow (AlgHom.ext (e g))
  have H := HasDefect.restrict h (arrow u) φ (act k (K := L)) eq
  have eg : downTo k L F ≫ arrow a = arrow u ≫ downTo k K E := by
    rw [downTo,downTo,arrow_comp,arrow_comp]
    exact congrArg arrow (AlgHom.ext fun t => (hi t).symm)
  have he : Describes (res _ (arrow a) x)
      (fun g j => Units.map i.toMonoidHom (c (φ g) (φ j))) := by
    unfold Describes
    rw [res_comp,eg,← res_comp]
    simp_rw [res_unit] at H
    exact H
  exact Subtype.ext (he.field.unique (h.field.baseChange a.toRingHom i φ hi e))

end
end ConjectureE.SheafLift.Third
