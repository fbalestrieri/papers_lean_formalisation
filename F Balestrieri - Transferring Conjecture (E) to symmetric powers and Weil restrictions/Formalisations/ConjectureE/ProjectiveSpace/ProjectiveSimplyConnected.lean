import ConjectureE.ProjectiveSpace.CoordinateLifts
import ConjectureE.Core.GeometricCovers
import ConjectureEGeometry.AuxiliaryProductGeometry

/-! # Connected finite étale covers of projective space -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ZeroCycles AuxiliaryProduct
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {X Y T S : Scheme.{0}} {k : Type} [Field k] {n : ℕ}

/-- Lifts that agree at one geometric point agree on a connected source,
since the diagonal is both open and closed. -/
theorem lifts_unique [PreconnectedSpace S] (p : T ⟶ Y) [IsSeparated p] [Etale p]
    (a b : S ⟶ T) (h : a ≫ p = b ≫ p) (x : Spec (.of k) ⟶ S) (e : x ≫ a = x ≫ b) :
    a = b := by
  let l := pullback.lift a b h
  let δ := pullback.diagonal p
  have hc : IsClopen (Set.range δ) := ⟨δ.isClosedMap.isClosed_range,δ.isOpenMap.isOpen_range⟩
  have hx : x ≫ l = (x ≫ a) ≫ δ := by
    apply pullback.hom_ext <;> simp [l,δ,e]
  have hU : l ⁻¹' Set.range δ = Set.univ := by
    apply (hc.preimage l.continuous).eq_univ
    let o := IsLocalRing.closedPoint k
    exact ⟨x o, (x ≫ a) o, congrArg (fun m : Spec (.of k) ⟶ pullback p p => m o) hx.symm⟩
  have hr : Set.range l ⊆ Set.range δ := by
    rintro _ ⟨z,rfl⟩
    exact show z ∈ l ⁻¹' Set.range δ by rw [hU]; trivial
  have hl := IsOpenImmersion.lift_fac δ l hr
  have h₁ := congrArg (· ≫ pullback.fst p p) hl
  have h₂ := congrArg (· ≫ pullback.snd p p) hl
  simp only [δ,l,Category.assoc,pullback.diagonal_fst,pullback.diagonal_snd,
    Category.comp_id,pullback.lift_fst,pullback.lift_snd] at h₁ h₂
  exact h₁.symm.trans h₂

theorem finite_etale_point [IsAlgClosed k] [PreconnectedSpace Y] [Nonempty T]
    (p : T ⟶ Y) [IsFinite p] [Etale p] (x : Spec (.of k) ⟶ Y) :
    ∃ z : Spec (.of k) ⟶ T, z ≫ p = x := by
  have hc : IsClopen (Set.range p) := ⟨p.isClosedMap.isClosed_range,p.isOpenMap.isOpen_range⟩
  haveI : Surjective p := ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty p))⟩
  let q := pullback.snd p x
  let U := pullback p x
  haveI : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace q
  haveI : Nonempty U := q.surjective.nonempty
  obtain ⟨y,hy⟩ := (dense_iff_closure_eq.mpr (closure_closedPoints (X := U))).nonempty
  refine ⟨pointOfClosedPoint q y hy ≫ pullback.fst p x, ?_⟩
  rw [Category.assoc,pullback.condition,← Category.assoc,pointOfClosedPoint_comp,Category.id_comp]

theorem standard_open_cover (k : Type) [Field k] (n : ℕ) :
    (⨆ i : Fin (n+1), Proj.basicOpen (projGrading k n) (MvPolynomial.X i)) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1,MvPolynomial.isHomogeneous_X _ i⟩)
  apply top_unique
  intro f hf
  clear hf
  induction f using MvPolynomial.induction_on with
  | C a => exact Subalgebra.algebraMap_mem _ (constantMap k n a)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

abbrev chartMap (k : Type) [Field k] {n : ℕ} (i : Fin (n+1)) :=
  Proj.awayι (projGrading k n) (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.zero_lt_one

def standardCover (k : Type) [Field k] (n : ℕ) : (Proj (projGrading k n)).OpenCover where
  I₀ := Fin (n+1)
  X i := Spec (.of (chartRing k i))
  f := chartMap k
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_,fun i => inferInstanceAs (IsOpenImmersion (chartMap k i))⟩
    have hx : x ∈ ⨆ i : Fin (n+1), Proj.basicOpen (projGrading k n) (MvPolynomial.X i) := by
      rw [standard_open_cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i,show x ∈ (chartMap k i).opensRange by simpa only [chartMap,Proj.opensRange_awayι] using hi⟩

/-- A pointed finite étale cover of projective space over any field
of characteristic zero has a section through its chosen rational point. -/
theorem projective_section [CharZero k] (p : T ⟶ Proj (projGrading k n)) [IsFinite p] [Etale p]
    (z : Spec (.of k) ⟶ T) (hz : z ≫ p = ones k n) :
    ∃ t : Proj (projGrading k n) ⟶ T, t ≫ p = 𝟙 _ ∧ ones k n ≫ t = z := by
  haveI := projectiveSpace_integral k n
  let C := standardCover k n
  let x (i : C.I₀) : Spec (.of k) ⟶ C.X i := Spec.map (CommRingCat.ofHom (onesEval k i))
  have hx (i) : x i ≫ C.f i = ones k n := ones_over i
  have localLift (i : C.I₀) : ∃ t : C.X i ⟶ T, t ≫ p = C.f i ∧ x i ≫ t = z := by
    obtain ⟨t,ht,he⟩ := lift_coordinates (chartConstants k i) (coordinate k i) i p z hz
      (onesEval k i) (onesEval_constants i) (onesEval_coord i) (coordinate_self i)
    exact ⟨t,ht.trans (universal_coordinate i),he⟩
  choose t ht he using localLift
  have agree (i j : C.I₀) :
      pullback.fst (C.f i) (C.f j) ≫ t i = pullback.snd (C.f i) (C.f j) ≫ t j := by
    let l := pullback.fst (C.f i) (C.f j)
    haveI := (l ≫ C.f i).isOpenEmbedding.preirreducibleSpace
    let y := pullback.lift (x i) (x j) ((hx i).trans (hx j).symm)
    apply lifts_unique p _ _ _ y
    · simp [y,he]
    · rw [Category.assoc,Category.assoc,ht,ht,pullback.condition]
  let g := C.glueMorphisms t agree
  have hg (i) : C.f i ≫ g = t i := C.ι_glueMorphisms _ _ _
  refine ⟨g, C.hom_ext _ _ (fun i => ?_), ?_⟩
  · rw [← Category.assoc,hg,ht,Category.comp_id]
  · have j : C.I₀ := (0 : Fin (n+1))
    rw [← hx j,Category.assoc,hg,he]

/-- Geometric simple connectedness of projective space in characteristic zero. -/
theorem projective_covers (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (m : ℕ) :
    TrivialCovers (Proj (projGrading L m)) := by
  intro T a ht ha et
  haveI := projectiveSpace_integral L m
  obtain ⟨z,hz⟩ := finite_etale_point a (ones L m)
  obtain ⟨s,hs,_⟩ := projective_section a z hz
  exact TrivialCovers.of_section a s hs

end
end ConjectureE.ProjectiveSpace
