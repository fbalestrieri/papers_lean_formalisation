import ConjectureE.GeometricCohomology.PairSequence

/-! # Extension of singular cochains along inclusions -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Cohomology

open CategoryTheory AlgebraicTopology

variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}

variable {f : C ⟶ D}

open CategoryTheory.Limits
open scoped Simplicial
variable {X Y Z : TopCat.{0}}

/-- Extension by zero on simplices outside a simplicial subset. -/
theorem extend_simplicial {P Q : SSet.{0}} (g : P ⟶ Q) (K : Type) [CommRing K] (n : ℕ)
    (hg : Function.Injective (g.app (Opposite.op (SimplexCategory.mk n)))) :
    Function.Surjective (res (SSet.chainComplexMap g (ModuleCat.of ℤ ℤ)) K n) := by
  intro x
  let R := ModuleCat.of ℤ ℤ
  let S := ModuleCat.of ℤ K
  let c : P _⦋n⦌ → (R ⟶ S) := fun σ => P.ιChainComplex σ ≫ ModuleCat.ofHom x
  let e : Q _⦋n⦌ → (R ⟶ S) := Function.extend (g.app _) c (fun _ => 0)
  let d : (Q.chainComplex R).X n ⟶ S := Sigma.desc e
  have he : (SSet.chainComplexMap g R).f n ≫ d = ModuleCat.ofHom x := by
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc,SSet.ι_chainComplexMap_f]
    change Sigma.ι _ _ ≫ Sigma.desc e = _
    rw [Sigma.ι_desc]
    exact hg.extend_apply c _ σ
  exact ⟨d.hom,congrArg ModuleCat.Hom.hom he⟩

abbrev push (i : Y ⟶ X) : chains Y ⟶ chains X :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map i

/-- All cochains on the vanishing sphere extend, in every degree. -/
theorem extend_singular {i : Y ⟶ X} (hi : Function.Injective i)
    (K : Type) [CommRing K] (n : ℕ) :
    Function.Surjective (res (push i) K n) := by
  haveI : Mono i := ConcreteCategory.mono_of_injective i hi
  apply extend_simplicial (TopCat.toSSet.map i)
  apply (mono_iff_injective _).mp
  infer_instance

end Node.Cohomology

end
end ConjectureE.GeometricCohomology
