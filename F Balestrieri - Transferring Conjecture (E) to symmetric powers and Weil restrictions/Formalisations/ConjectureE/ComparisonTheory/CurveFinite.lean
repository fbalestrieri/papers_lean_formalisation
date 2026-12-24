import ConjectureE.ComparisonTheory.CurveSection

/-! # One étale neighbourhood killing all projective characters -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision Lefschetz
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

open AlgebraicGeometry CategoryTheory.Limits ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification Lefschetz.Analytic

variable {X Y S T U V W : Scheme.{0}} {p : X ⟶ Spec CField}
    {q : Y ⟶ Spec CField} {m n : ℕ}

open AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
    {e : ℕ} [NeZero e]

theorem compact_characters (A : TopCat.{0}) [CompactSpace A] [T2Space A]
    (hc : LocallyContractibleSpace A) (K : Type) [CommRing K] [Finite K] :
    Finite (Singular A K 1) := by
  haveI := projective_zero A
  haveI := integral_finite A hc 1
  obtain ⟨m,s,hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := integral A 1)
  let f := singularUniversal A K 0
  exact Finite.of_injective (fun a : Singular A K 1 => fun i => f a (s i))
    (fun _ _ h => f.injective (LinearMap.ext_on_range hs (congrFun h)))

theorem common_point (f : Y ⟶ X) (g : T ⟶ X) [Etale f] [Etale g]
    [Nonempty Y] [Nonempty T] [PreirreducibleSpace X] : Nonempty (pullback f g : Scheme) := by
  obtain ⟨_,⟨a,rfl⟩,v,hv⟩ :=
    (f.isOpenMap.isOpen_range.dense (Set.range_nonempty f)).inter_open_nonempty
      _ g.isOpenMap.isOpen_range (Set.range_nonempty g)
  obtain ⟨z,_⟩ := Scheme.Pullback.exists_preimage_pullback v a hv
  exact ⟨z⟩

theorem over_comp {r : T ⟶ Spec CField}
    {f : Y ⟶ X} {g : T ⟶ Y} {k : T ⟶ X} (hf : f ≫ p = q) (hg : g ≫ q = r)
    (hk : k ≫ p = r) (he : g ≫ f = k) :
    analyticMap g hg ≫ analyticMap f hf = analyticMap k hk := by
  subst k
  ext x
  exact Category.assoc _ _ _

theorem zero_further {K : Type} [CommRing K] {a : Singular (points p) K m}
    {f : Y ⟶ X} {k : T ⟶ X} {r : T ⟶ Spec CField} (g : T ⟶ Y) (he : g ≫ f = k)
    {hf : f ≫ p = q} {hk : k ≫ p = r} (h : restrict (analyticMap f hf) K m a = 0) :
    restrict (analyticMap k hk) K m a = 0 := by
  have hg : g ≫ q = r := by rw [← hf,← Category.assoc,he,hk]
  rw [← over_comp hf hg hk he,restrict_comp,h,map_zero]

theorem common_etale [IrreducibleSpace X] {K : Type} [CommRing K]
    (M : Set (Singular (points p) K m)) (h : M.Finite)
    (H : ∀ a ∈ M, ∃ (Y : Scheme.{0}) (f : Y ⟶ X), Etale f ∧ Nonempty Y ∧
      restrict (analyticMap f (show f ≫ p = f ≫ p from rfl)) K m a = 0) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), Etale f ∧ Nonempty Y ∧
      ∀ a ∈ M, restrict (analyticMap f (show f ≫ p = f ≫ p from rfl)) K m a = 0 := by
  induction M,h using Set.Finite.induction_on with
  | empty => exact ⟨X,𝟙 X,inferInstance,inferInstance,fun _ h => False.elim h⟩
  | @insert a M _ _ ih =>
    obtain ⟨Y,f,hf,hy,ha⟩ := H a (Set.mem_insert _ _)
    obtain ⟨T,g,hg,ht,hM⟩ := ih (fun b hb => H b (Set.mem_insert_of_mem _ hb))
    refine ⟨pullback f g,pullback.fst f g ≫ f,inferInstance,common_point f g,?_⟩
    intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl|hb
    · exact zero_further (pullback.fst f g) rfl ha
    exact zero_further (pullback.snd f g) pullback.condition.symm (hM b hb)

theorem projective_all [SmoothOfRelativeDimension m p] [IsClosedImmersion j]
    [IsProper p] [AlgebraicGeometry.IsIntegral X] (hj : j ≫ projectiveStructure ℂ n = p)
    (e : ℕ) [NeZero e] :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), Etale f ∧ Nonempty Y ∧
      ∀ a : Singular (points p) (ZMod e) 1,
        restrict (analyticMap f (show f ≫ p = f ≫ p from rfl)) (ZMod e) 1 a = 0 := by
  haveI := Analytic.compact j hj
  haveI := Analytic.hausdorff j hj
  haveI := Connected.smooth_contractible p m
  haveI := compact_characters (points p) StronglyLocallyContractibleSpace.locallyContractible
    (ZMod e)
  obtain ⟨Y,f,hf,hy,h⟩ := common_etale (Set.univ : Set (Singular (points p) (ZMod e) 1))
    Set.finite_univ (fun a _ => projective_character (m := m) hj a)
  exact ⟨Y,f,hf,hy,fun a => h a (Set.mem_univ _)⟩

end
end ConjectureE.ComparisonTheory.Curve
