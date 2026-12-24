import ConjectureE.GeometricCohomology.SimplexCochains

/-! # Degree zero singular cohomology and connectedness -/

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

abbrev Sing (X : TopCat.{0}) := TopCat.toSSet.obj X

theorem zero_d (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (u : Cochain C K 0) :
    d C K 0 0 u = 0 := by
  ext y
  rw [d_apply,C.shape _ _ (by decide),ModuleCat.hom_zero,LinearMap.zero_apply,map_zero,
    LinearMap.zero_apply]

theorem same_zero_cochain {i j : Y ⟶ X} (h : TopCat.Homotopy i j)
    (u : cocycles (chains X) K 0) : res (push i) K 0 u.val = res (push j) K 0 u.val := by
  have he := homotopy_coboundary (h.singularChainComplexFunctorObjMap (ModuleCat.of ℤ ℤ)) u
  change d (chains Y) K 0 0 _ = _ at he
  rw [zero_d] at he
  exact sub_eq_zero.mp he.symm

abbrev Domain (n : ℕ) := SimplexCategory.toTop.{0}.obj ⦋n⦌

def universal (n : ℕ) : (Sing (Domain n)) _⦋n⦌ := ULift.up (𝟙 (Domain n))

theorem vertex_path [PathConnectedSpace X] (s t : Domain 0 ⟶ X) :
    Nonempty (TopCat.Homotopy s t) := by
  obtain ⟨p⟩ := PathConnectedSpace.joined (s default) (t default)
  exact ⟨⟨⟨fun z => p z.1,p.continuous.comp continuous_fst⟩,
    fun x => p.source.trans (congrArg s (Subsingleton.elim _ x)),
    fun x => p.target.trans (congrArg t (Subsingleton.elim _ x))⟩⟩

theorem zero_constant [PathConnectedSpace X] (u : cocycles (chains X) K 0)
    (s t : (Sing X) _⦋0⦌) : u.val (simplex (Sing X) s) = u.val (simplex (Sing X) t) := by
  let i : Domain 0 ⟶ X := s.down
  let j : Domain 0 ⟶ X := t.down
  obtain ⟨h⟩ := vertex_path i j
  have he := DFunLike.congr_fun (same_zero_cochain h u)
    (simplex (Sing (Domain 0)) (universal 0))
  change u.val (((SSet.chainComplexMap (TopCat.toSSet.map i) (ModuleCat.of ℤ ℤ)).f 0).hom _) =
    u.val (((SSet.chainComplexMap (TopCat.toSSet.map j) (ModuleCat.of ℤ ℤ)).f 0).hom _) at he
  rw [simplex_map,simplex_map] at he
  exact he

def constZero (P : SSet.{0}) (a : K) : cocycles (integral P) K 0 :=
  ⟨assign P (fun _ => a),by
    apply LinearMap.mem_ker.mpr
    apply simplex_ext
    intro σ
    rw [d_simplex]
    simp [Fin.sum_univ_two,assign_simplex]⟩

theorem zero_surjective [PathConnectedSpace Y] (i : Y ⟶ X) (K : Type) [CommRing K] :
    Function.Surjective (restrict i K 0) := by
  intro z
  obtain ⟨u,rfl⟩ := (boundaries (chains Y) K 0).mkQ_surjective z
  let y := Classical.arbitrary Y
  let s : (Sing Y) _⦋0⦌ := ULift.up (TopCat.ofHom (ContinuousMap.const (Domain 0) y))
  let a := u.val (simplex (Sing Y) s)
  let c := constZero (Sing X) a
  refine ⟨cls c,?_⟩
  change cls (cycleMap (push i) (RingHom.id K) 0 c) = cls u
  apply congrArg cls
  apply Subtype.ext
  apply simplex_ext (P := Sing Y)
  intro t
  change assign (Sing X) (fun _ : (Sing X) _⦋0⦌ => a)
      (((SSet.chainComplexMap (TopCat.toSSet.map i) (ModuleCat.of ℤ ℤ)).f 0).hom (simplex (Sing Y) t)) = _
  rw [simplex_map,assign_simplex]
  exact zero_constant u s t

theorem zero_class_eq [PathConnectedSpace X] (u : cocycles (chains X) K 0)
    (s : (Sing X) _⦋0⦌) :
    cls u = cls (constZero (Sing X) (u.val (simplex (Sing X) s))) := by
  apply congrArg cls
  apply Subtype.ext
  apply simplex_ext (P := Sing X)
  intro t
  exact (zero_constant u t s).trans (assign_simplex (Sing X)
    (fun _ : (Sing X) _⦋0⦌ => u.val (simplex (Sing X) s)) t).symm

def vertexCycle (s : (Sing X) _⦋0⦌) : cycles (chains X) 0 :=
  ⟨simplex (Sing X) s,by
    apply LinearMap.mem_ker.mpr
    rw [(chains X).shape _ _ (by decide),ModuleCat.hom_zero,LinearMap.zero_apply]⟩

/-- Evaluation at a vertex identifies degree zero cohomology with
the coefficient ring on a path connected space. -/
def zeroEquiv [PathConnectedSpace X] (s : (Sing X) _⦋0⦌) :
    Singular X K 0 ≃ₗ[K] K :=
  LinearEquiv.ofBijective (evaluate K (vertexCycle s)) (by
    constructor
    · intro a b h
      obtain ⟨u,rfl⟩ := (boundaries (chains X) K 0).mkQ_surjective a
      obtain ⟨v,rfl⟩ := (boundaries (chains X) K 0).mkQ_surjective b
      exact (zero_class_eq u s).trans ((congrArg
        (fun c => cls (constZero (Sing X) c)) h).trans (zero_class_eq v s).symm)
    · intro a
      exact ⟨cls (constZero (Sing X) a),assign_simplex (Sing X) (fun _ => a) s⟩)

theorem one_pair [PathConnectedSpace Y] {i : Y ⟶ X} (hi : Function.Injective i)
    [Subsingleton (Singular X K 1)] : Subsingleton (Relative (push i) K 1) :=
  relative_one (extend_singular hi K 0) (zero_surjective i K)

end Node.Cohomology

end
end ConjectureE.GeometricCohomology
