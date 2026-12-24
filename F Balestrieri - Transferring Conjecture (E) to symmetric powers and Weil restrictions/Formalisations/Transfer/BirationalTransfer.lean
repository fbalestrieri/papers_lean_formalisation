import Transfer.BirationalMove
import Transfer.PushdownCriterion
import Transfer.SymmetricComparison
import Transfer.Targets
import Transfer.PicardFiniteness

/-! # Primary orthogonality under rational maps -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Transfer.Birational
open GeometricModels ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y U : Scheme.{0}} {k : Type} [Field k] [NumberField k]
    {p : X ⟶ space k} {q : Y ⟶ space k} [IsProper p] [IsProper q] {P : Finset ℕ}

/-- Rational maps to proper targets preserve primary orthogonality on
families contained in their domain. -/
theorem push_primary (hp : Variety p) (fin : FiniteOverExtensions p)
    (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U] (i : U ⟶ Y)
    (hi : i ≫ q = j ≫ p) (t : Points p) (ht : PrimaryOrthogonal p P t)
    (u : ∀ v : Place k, space v.FieldAt ⟶ U)
    (hu : ∀ v, (t v).val ≫ projection v.FieldAt p = u v ≫ j) :
    ∃ y : Points q, PrimaryOrthogonal q P y ∧
      ∀ v, (y v).val ≫ projection v.FieldAt q = u v ≫ i := by
  have he (v : Place k) : (u v ≫ i) ≫ q = 𝟙 _ ≫ toBase k v.FieldAt := by
    rw [Category.assoc,hi,← Category.assoc,← hu,Category.assoc]
    change _ ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.condition,← Category.assoc,(t v).property]
  let y : Points q := fun v => ⟨pullback.lift _ _ (he v),pullback.lift_snd ..⟩
  have hy (v : Place k) : (y v).val ≫ projection v.FieldAt q = u v ≫ i := pullback.lift_fst ..
  haveI := hp.integral
  haveI := hp.smooth
  refine ⟨y,?_,hy⟩
  intro b hb
  haveI := finite_modulo_self p fin
  obtain ⟨c,hc⟩ := Symmetric.pull_rational p hp (first_of_picard hp (picard_of_finite hp))
    j q i hi b
  have hP : Primary P c := by
    obtain ⟨r,hr⟩ := hb
    refine ⟨r,open_brauer_injective p j ?_⟩
    rw [map_nsmul,hc,← map_nsmul,hr,map_zero,map_zero]
  refine Eq.trans ?_ (ht c hP)
  change (∑ᶠ v, invariant q local_line (canonical k) v (targets q y v) b) =
    ∑ᶠ v, invariant p local_line (canonical k) v (targets p t v) c
  apply finsum_congr
  intro v
  apply congrArg (canonical k v)
  change localEval q v (local_line v) (targets q y v) b =
    localEval p v (local_line v) (targets p t v) c
  rw [localEval_target,localEval_target,hy,hu,brauerPullback_comp,brauerPullback_comp,
    AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,hc]

omit [NumberField k] [IsProper p] [IsProper q] in
theorem common_extension (C : CommonOpen p q) (L : Type) [Field L] [Algebra k L] :
    CommonOpen (structureMap L p) (structureMap L q) := by
  obtain ⟨U,hU,j,i,hj,hi,h⟩ := C
  let D := (⟨U,j,i,h.symm⟩ : Symmetric.Bridge p q).change L
  exact ⟨_,D.inhabited,D.left,D.right,D.leftOpen,D.rightOpen,D.comm.symm⟩

omit [IsProper p] [IsProper q] in
/-- The common open identifies Brauer quotients after every finite extension. -/
theorem finite_of_common_open (hp : Variety p) (fin : FiniteOverExtensions p)
    (hq : Variety q) (C : CommonOpen p q) : FiniteOverExtensions q := by
  obtain ⟨U,hU,j,i,hj,hi,h⟩ := C
  let D : Symmetric.Bridge p q := ⟨U,j,i,h.symm⟩
  intro L _ _ _
  haveI := NumberField.of_module_finite k L
  haveI := hp.proper p
  haveI := finite_modulo_self p fin
  haveI : Finite (ModuloConstants (structureMap L p)) := fin L
  let e := (D.change L).compareModulo
    (ProjectiveSpace.variety_extension p hp (toBase k L))
    (ProjectiveSpace.variety_extension q hq (toBase k L))
    (Symmetric.first_extend (first_of_picard hp (picard_of_finite hp)))
  exact Finite.of_surjective e e.surjective

/-- Transfer a single instance of Proposition 4.2 across a common open.
All the input and output congruences use the ordinary local Chow groups. -/
theorem point_approximation (hp : Variety p) (hq : Variety q)
    (fin : FiniteOverExtensions q) [Finite (ModuloConstants q)] (C : CommonOpen p q)
    {n : ℕ+} (app : PointApproximationAt p n P) : PointApproximationAt q n P := by
  obtain ⟨U,hU,j,i,hj,hi,h⟩ := C
  obtain ⟨G,hG⟩ := graph hp hq.projective j i h.symm
  intro S hS y hy
  obtain ⟨y',u,hy',hu,he⟩ := move_primary hq i y hy n
  obtain ⟨x,hx,hx'⟩ := push_primary hq fin i j h y' hy' u hu
  obtain ⟨z,hz,hz'⟩ := app S hS x hx
  exact ⟨G.action z,(G.degree z).trans hz,fun v hv =>
    (Graph.congr hG (x v) (y' v) (u v) (hx' v) (hu v) z (hz' v hv)).trans (he v)⟩

theorem transfer (hp : Variety p) (hq : Variety q) (fin : FiniteOverExtensions q)
    (C : CommonOpen p q) (app : PrimaryPointApproximation p) :
    PrimaryPointApproximation q := by
  intro n
  obtain ⟨P,hP,hP',h⟩ := app n
  refine ⟨P,hP,hP',?_⟩
  intro L _ _ _
  haveI : Finite (ModuloConstants (structureMap L q)) := fin L
  exact point_approximation (ProjectiveSpace.variety_extension p hp (toBase k L))
    (ProjectiveSpace.variety_extension q hq (toBase k L))
    (SheafLift.Cyclic.finite_after q fin L) (common_extension C L) (h L)

/-- Choose the same set of primes from the degree of one closed point,
independently of all auxiliary number fields. -/
theorem approximation_of_reference (hp : Variety p)
    (h : ∀ (x : ClosedPoint X) (n : ℕ+) (P : Finset ℕ),
      (∀ l : ℕ, Nat.Prime l → l ∣ n.val * (degree p (point x)).toNat → l ∈ P) →
        ∀ (L : Type) [Field L] [NumberField L] [Algebra k L] [Module.Finite k L],
          PointApproximationAt (structureMap L q) n P) :
    PrimaryPointApproximation q := by
  haveI := hp.nonempty
  haveI := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x,hx⟩ := (dense_iff_closure_eq.mpr (closure_closedPoints (X := X))).nonempty
  let a : ClosedPoint X := ⟨x,hx⟩
  intro n
  let d := (degree p (point a)).toNat
  have hd : 0 < d := by have hpos := degree_point_pos p a; unfold d; omega
  have hn := (Nat.mul_pos n.property hd).ne'
  let P := (n.val * d).primeFactors
  have hP (l : ℕ) (hl : Nat.Prime l) (hld : l ∣ n.val*d) : l ∈ P :=
    Nat.mem_primeFactors.mpr ⟨hl,hld,hn⟩
  exact ⟨P,fun _ h' => (Nat.mem_primeFactors.mp h').1,
    fun l hl h' => hP l hl (dvd_mul_of_dvd_left h' d),fun L _ _ _ => h a n P hP L⟩

/-- In particular, a variety satisfying the hypotheses of Theorem 1.2
already satisfies the uniform point approximation criterion. -/
theorem approximation_of_exact (hp : Variety p) (hE : ExactAfter p)
    (fin : FiniteOverExtensions p) : PrimaryPointApproximation p := by
  apply approximation_of_reference hp
  intro x n P hP L _ _ _ _ S _ t ht
  obtain ⟨z,hz,h⟩ := uniform_primary hp hE fin x n P hP L t ht
  exact ⟨z,hz,fun v _ => h v⟩

end
end ConjectureE.Transfer.Birational
