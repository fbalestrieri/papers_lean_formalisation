import ConjectureE.GeometricCohomology.ConnectedDegreeZero
import Mathlib.Topology.Homotopy.Contractible

/-! # Vanishing on contractible spaces and pointed relative cohomology -/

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

theorem d_constant (P : SSet.{0}) {u : Cochain (integral P) K n} {a : K}
    (hu : ∀ σ, u (simplex P σ) = a) (τ : P _⦋n+1⦌) :
    d (integral P) K n (n+1) u (simplex P τ) = if Even n then 0 else a := by
  rw [d_simplex]
  simp only [hu,← Finset.sum_smul,Fin.sum_neg_one_pow,show Even (n+2) ↔ Even n by
    rw [Nat.even_add]; simp]
  split <;> simp

theorem positive_constant (P : SSet.{0}) (u : cocycles (integral P) K (n+1))
    (a : K) (hu : ∀ σ, u.val (simplex P σ) = a)
    (τ : P _⦋n+2⦌) : cls u = 0 := by
  by_cases hn : Even n
  · have he := d_constant P hu τ
    rw [show d (integral P) K (n+1) (n+2) u.val = 0 from u.property,
      LinearMap.zero_apply,if_neg (show ¬Even (n+1) by simp [Nat.even_add_one,hn])] at he
    have hz : u = 0 := Subtype.ext (simplex_ext (P := P) (fun σ => (hu σ).trans he.symm))
    rw [hz,cls,map_zero]
  · apply (cls_zero u).mpr
    rw [Nat.add_sub_cancel]
    refine ⟨assign P (fun _ => a),simplex_ext (P := P) ?_⟩
    intro σ
    rw [d_constant P (assign_simplex P (fun _ => a)),if_neg hn,hu]

abbrev constant (Y : TopCat.{0}) (x : X) : Y ⟶ X :=
  TopCat.ofHom (ContinuousMap.const Y x)

theorem constant_zero (Y : TopCat.{0}) [Nonempty Y] (x : X)
    (z : Singular X K (n+1)) : restrict (constant Y x) K _ z = 0 := by
  obtain ⟨u,rfl⟩ := (boundaries (chains X) K (n+1)).mkQ_surjective z
  let c : (Sing X) _⦋n+1⦌ := ULift.up (constant (Domain (n+1)) x)
  let v := cycleMap (push (constant Y x)) (RingHom.id K) (n+1) u
  refine positive_constant (Sing Y) v (u.val (simplex (Sing X) c)) ?_
    (ULift.up (constant (Domain (n+2)) (Classical.arbitrary Y)))
  intro σ
  change u.val (((SSet.chainComplexMap (TopCat.toSSet.map (constant Y x))
    (ModuleCat.of ℤ ℤ)).f (n+1)).hom (simplex (Sing Y) σ)) = _
  rw [simplex_map]
  rfl

theorem contractible_zero (X : TopCat.{0}) [ContractibleSpace X] (K : Type) [CommRing K]
    (n : ℕ) : Subsingleton (Singular X K (n+1)) := by
  obtain ⟨x,⟨h⟩⟩ := id_nullhomotopic X
  haveI : Nonempty X := ⟨x⟩
  have hz (z : Singular X K (n+1)) : z = 0 :=
    (restrict_id z).symm.trans
      ((restrict_homotopy (i := 𝟙 X) (j := constant X x) h z).trans (constant_zero X x z))
  exact ⟨fun z w => (hz z).trans (hz w).symm⟩

/-- Marking a contractible subspace does not change positive-degree
cohomology. This includes marking the node in the collapsed fibre. -/
theorem forget_contractible {i : Y ⟶ X} [ContractibleSpace Y] (hi : Function.Injective i)
    (K : Type) [CommRing K] (n : ℕ) :
    Function.Bijective (forgetRel (push i) K (n+1)) := by
  constructor
  · apply forgetRel_injective (extend_singular hi K (n-1))
    cases n with
    | zero => exact zero_surjective i K
    | succ m =>
      haveI := contractible_zero Y K m
      exact fun _ => ⟨0,Subsingleton.elim _ _⟩
  · intro z
    haveI := contractible_zero Y K n
    exact (exact_restriction (n := n+1)
      (extend_singular hi K (n+1-1)) z).mp (Subsingleton.elim _ _)

end Node.Cohomology

end
end ConjectureE.GeometricCohomology
