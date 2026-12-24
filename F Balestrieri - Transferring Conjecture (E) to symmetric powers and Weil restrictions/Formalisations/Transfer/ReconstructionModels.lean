import Transfer.Reconstruction
import Transfer.SymmetricIsomorphism
import Transfer.SymmetricModels

/-! # Proposition 4.2 for all smooth projective models -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.WeilEvaluation
namespace ConjectureE.Transfer.Reconstruction
open ZeroCycle Adelic GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    {X Y : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k} [IsProper p] [IsProper q]
    {σ : Type} {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)}
    [IsClosedImmersion i] {m : ℕ} {l : Fin m}

theorem primes_only {P : Finset ℕ} (t : Points p) (h : PrimaryOrthogonal p P t) :
    PrimaryOrthogonal p (P.filter Nat.Prime) t := by
  intro b hb
  obtain ⟨r,hr⟩ := hb
  apply h
  have he : (P.filter Nat.Prime).prod id ∣ P.prod id :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ P)
  obtain ⟨d,hd⟩ := pow_dvd_pow_of_dvd he r
  exact ⟨r,by rw [hd,mul_comm,mul_smul,hr,smul_zero]⟩

/-- The construction on a marked smooth model. An auxiliary place ensures
a point of the graph domain even when the prescribed set is empty. -/
theorem marked (M : MarkedResolution p i l) (hp : Variety p)
    (hE : ExactAfter p) (fin : FiniteOverExtensions p)
    [Nonempty (globalConfiguration p (i := i) (Fin m)).toScheme]
    (x₀ : ClosedPoint X) (n : ℕ+) (P : Finset ℕ)
    (hP : ∀ l : ℕ, Nat.Prime l → l ∣ n.val * (degree p (point x₀)).toNat → l ∈ P) :
    PointApproximationAt (structureMap L M.s) n P := by
  intro S hS t ht
  letI (v : Place L) : Algebra k v.FieldAt :=
    ((algebraMap L v.FieldAt).comp (algebraMap k L)).toAlgebra
  haveI (v : Place L) : IsScalarTower k L v.FieldAt := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Finite (ModuloConstants (structureMap L p)) := fin L
  let v : Place L := .finite Place.finite_nonempty.some
  have h := Symmetric.proposition_3_4_marked M hp (P.filter Nat.Prime)
    (fun _ hl => (Finset.mem_filter.mp hl).2) n (insert v S) (hS.insert v) t (primes_only t ht)
  obtain ⟨a,ha,ha'⟩ := of_realised hp hE fin x₀ n _
    (fun l hl hd => Finset.mem_filter.mpr ⟨hP l hl hd,hl⟩)
    (insert v S) (Set.insert_nonempty v S) t h
  exact ⟨a,ha,fun w hw => ha' w (.inr hw)⟩

/-- An actual solution of Conjecture (E) after every finite extension
supplies approximation at the same prime set on X itself. -/
theorem degree_one (hp : Variety p) (hE : ExactAfter p) (fin : FiniteOverExtensions p)
    (x₀ : ClosedPoint X) (n : ℕ+) (P : Finset ℕ)
    (hP : ∀ l : ℕ, Nat.Prime l → l ∣ n.val * (degree p (point x₀)).toNat → l ∈ P) :
    PointApproximationAt (structureMap L p) n P := by
  intro S _ t ht
  obtain ⟨a,ha,h⟩ := uniform_primary hp hE fin x₀ n P hP L t ht
  exact ⟨a,ha,fun v _ => h v⟩

end
end ConjectureE.Transfer.Reconstruction

namespace ConjectureE.Transfer
open ZeroCycle Adelic GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    {X Y : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k} [IsProper p] [IsProper q]

omit [IsProper p] [IsProper q] in
/-- Finiteness modulo constants on every smooth projective model,
using the comparison on the chosen common open at each extension. -/
theorem symmetric_finite (hp : Variety p)
    (fin : FiniteOverExtensions p) (hq : Variety q) {m : ℕ} (model : SymmetricModel p m q) :
    FiniteOverExtensions q := by
  rcases model.cases hp with C | ⟨hm,dim,d,i,_,_,U,hU,j,a,hj,ha,h⟩
  · exact Birational.finite_of_common_open hp fin hq C
  haveI := hp.proper p
  haveI := finite_modulo_self p fin
  have ht := picard_of_finite hp
  intro F _ _ _
  haveI := NumberField.of_module_finite k F
  haveI : Finite (ModuloConstants (structureMap F p)) := fin F
  let C : Symmetric.Bridge (configurationStructure p (i := i) (Fin m)) q :=
    ⟨U,j,a,h.symm⟩
  obtain ⟨e,-⟩ := (Symmetric.lemma_3_3_i F C hp hq ht ⟨0,by omega⟩ dim).2
  exact Finite.of_surjective e e.surjective

/-- Proposition 4.2, including the case m = 1. The conclusion uses
ordinary Chow classes at every prescribed completion. -/
theorem proposition_4_2 (hp : Variety p)
    (hE : ExactAfter p) (fin : FiniteOverExtensions p)
    {m : ℕ} (hq : Variety q) (model : SymmetricModel p m q)
    (x₀ : ClosedPoint X) (n : ℕ+) (P : Finset ℕ)
    (hP : ∀ l : ℕ, Nat.Prime l → l ∣ n.val * (degree p (point x₀)).toNat → l ∈ P) :
    PointApproximationAt (structureMap L q) n P := by
  have hf := symmetric_finite hp fin hq model
  haveI : Finite (ModuloConstants (structureMap L q)) := hf L
  have hL : Variety (structureMap L q) := ProjectiveSpace.variety_extension q hq (toBase k L)
  have hfL : FiniteOverExtensions (structureMap L q) := Cyclic.finite_after q hf L
  rcases model.cases hp with C | ⟨hm,dim,d,i,hi,_,U,hU,j,a,hj,ha,h⟩
  · exact Birational.point_approximation (ProjectiveSpace.variety_extension p hp (toBase k L))
      hL hfL (Birational.common_extension C L) (Reconstruction.degree_one hp hE fin x₀ n P hP)
  haveI := nontrivial_of_positive dim
  let l : Fin m := ⟨0,by omega⟩
  obtain ⟨M⟩ := resolution_of_positive (i := i) l hp hm
  haveI := ordered_nonempty (i := i) hp hm
  have C : CommonOpen M.s q := ⟨U,hU,j ≫ M.o,a,inferInstance,ha,by rw [Category.assoc,M.ho,h]⟩
  exact Birational.point_approximation
    (ProjectiveSpace.variety_extension M.s M.variety (toBase k L))
    hL hfL (Birational.common_extension C L) (Reconstruction.marked M hp hE fin x₀ n P hP)

end
end ConjectureE.Transfer
