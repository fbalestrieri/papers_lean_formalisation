import ConjectureE.GeometricCohomology.SingularHomotopy

/-! # Singular chains and cochains in coordinates on simplices -/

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

variable {P Q : SSet.{0}}

abbrev integral (P : SSet.{0}) := P.chainComplex (ModuleCat.of ℤ ℤ)

def simplex (P : SSet.{0}) {n : ℕ} (σ : P _⦋n⦌) : ↥((integral P).X n) :=
  (P.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom (1 : ℤ)

theorem simplex_map (g : P ⟶ Q) (σ : P _⦋n⦌) :
    ((SSet.chainComplexMap g (ModuleCat.of ℤ ℤ)).f n).hom (simplex P σ) =
      simplex Q (g.app _ σ) := by
  rw [simplex,← LinearMap.comp_apply,← ModuleCat.hom_comp,SSet.ι_chainComplexMap_f]
  rfl

theorem simplex_boundary (P : SSet.{0}) (σ : P _⦋n+1⦌) :
    ((integral P).d (n+1) n).hom (simplex P σ) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • simplex P (P.δ i σ) := by
  rw [simplex,← LinearMap.comp_apply,← ModuleCat.hom_comp,SSet.ιChainComplex_d,
    ModuleCat.hom_sum,LinearMap.sum_apply]
  simp only [ModuleCat.hom_zsmul,simplex]
  rfl

theorem simplex_ext {M : Type} [AddCommGroup M] [Module ℤ M]
    {u v : ↥((integral P).X n) →ₗ[ℤ] M}
    (h : ∀ σ, u (simplex P σ) = v (simplex P σ)) : u = v := by
  change (ModuleCat.ofHom u : (integral P).X n ⟶ ModuleCat.of ℤ M).hom =
    (ModuleCat.ofHom v : (integral P).X n ⟶ ModuleCat.of ℤ M).hom
  apply congrArg ModuleCat.Hom.hom
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  ext
  exact h σ

def assign (P : SSet.{0}) (u : P _⦋n⦌ → K) : Cochain (integral P) K n :=
  (Sigma.desc (fun σ : P _⦋n⦌ =>
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ K (u σ)) :
      ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ K))).hom

theorem assign_simplex (P : SSet.{0}) (u : P _⦋n⦌ → K) (σ : P _⦋n⦌) :
    assign P u (simplex P σ) = u σ := by
  rw [assign,simplex,← LinearMap.comp_apply,← ModuleCat.hom_comp]
  unfold SSet.ιChainComplex
  rw [Sigma.ι_desc]
  change (1 : ℤ) • u σ = _
  rw [one_smul]

theorem d_simplex (P : SSet.{0}) (u : Cochain (integral P) K n)
    (σ : P _⦋n+1⦌) :
    d (integral P) K n (n+1) u (simplex P σ) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • u (simplex P (P.δ i σ)) := by
  rw [d_apply,simplex_boundary,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_zsmul _ _ _

end Node.Cohomology

end
end ConjectureE.GeometricCohomology
