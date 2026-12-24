import ConjectureE.Hypersurface.SimpleSection
import ConjectureE.ProjectiveSpace.ConeChart

/-! # Prescribing simple zeros at a finite set of points -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hypersurface
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "G" => projGrading k n
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension

variable {u : Y ⟶ X} {j : X ⟶ Proj (projGrading k n)}
    {p : X ⟶ Spec (.of R)} {F : MvPolynomial (Fin (n+1)) R}

variable {m : ℕ}

variable {M : Set X} {x : X}

theorem derivative_square [Algebra R A] (I : Ideal A) (δ : Derivation R A A)
    {a : A} (h : a ∈ I^2) : δ a ∈ I := by
  rw [pow_two] at h
  refine Submodule.mul_induction_on (C := fun z => δ z ∈ I) h ?_ ?_
  · intro x hx y hy
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact I.add_mem (I.mul_mem_right _ hx) (I.mul_mem_right _ hy)
  · intro x y hx hy
    rw [map_add]
    exact I.add_mem hx hy

theorem transverse_add {c : R →+* A} {a b : A} {z : Spec (.of A)}
    (h : Transverse c a z) (hb : b ∈ z.asIdeal^2) : Transverse c (b+a) z := by
  letI := c.toAlgebra
  obtain ⟨δ,hδ⟩ := h
  refine ⟨δ,?_⟩
  rw [map_add,z.asIdeal.add_mem_iff_right (derivative_square _ δ hb)]
  exact hδ

theorem transverse_mul {c : R →+* A} {a b : A} {z : Spec (.of A)}
    (h : Transverse c a z) (ha : a ∈ z.asIdeal) (hb : b ∉ z.asIdeal) :
    Transverse c (a*b) z := by
  letI := c.toAlgebra
  obtain ⟨δ,hδ⟩ := h
  refine ⟨δ,?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,z.asIdeal.add_mem_iff_right
    (z.asIdeal.mul_mem_right _ ha)]
  exact z.2.mul_notMem hb hδ

theorem marks_closed (hM : M.Finite) (hc : ∀ x ∈ M, IsClosed {x}) : IsClosed M := by
  simpa only [Set.biUnion_of_singleton] using hM.isClosed_biUnion (f := fun x => {x}) hc

theorem separating (j : X ⟶ Proj G) [IsClosedImmersion j] (hM : IsClosed M) (hx : x ∉ M) :
    ∃ (d : ℕ) (g : Poly k), g.IsHomogeneous d ∧ 0 < d ∧
      M ⊆ locus j g ∧ x ∉ locus j g := by
  obtain ⟨B,hx',h⟩ := Patch.refine_open j hM.isOpen_compl (x := x) hx
  rw [Patch.inc,IsAffineOpen.range_fromSpec] at hx' h
  refine ⟨_,_,B.hom,B.positive,?_,fun a => (mem_locus _ _).mp a hx'⟩
  exact fun y hy => (mem_locus _ _).mpr fun t => h t hy

def Simple (C : Coordinates j x) (F : Poly k) : Prop :=
  C.eval F ∈ C.z.asIdeal ∧ Transverse C.r (C.eval F) C.z

def Double (j : X ⟶ Proj G) (x : X) (F : Poly k) : Prop :=
  ∀ C : Coordinates j x, C.eval F ∈ C.z.asIdeal ^ 2

theorem separate_mark [CharZero k] [IsClosedImmersion j] {p : X ⟶ Spec (.of k)}
    [SmoothOfRelativeDimension (m+1) p] (hj : j ≫ projectiveStructure k n = p)
    (hM : M.Finite) (hc : ∀ y ∈ M, IsClosed {y}) (hx : x ∈ M) :
    ∃ (C : Coordinates j x) (N : ℕ), ∀ d ≥ N, ∃ F : Poly k, F.IsHomogeneous d ∧
      Simple C F ∧ ∀ y ∈ M, y ≠ x → Double j y F := by
  obtain ⟨C,hC⟩ := Coordinates.exists_standard (m := m+1) j hj x
  obtain ⟨e,F,hF,hz,hs⟩ := C.simple (hc _ hx) hC
  have H := marks_closed (M := M \ {x}) (hM.diff) fun y hy => hc y hy.1
  obtain ⟨r,g,hg,hr,hV,hN⟩ := separating j H (x := x) (by simp)
  have hn := mt (C.mem hg hr).mpr hN
  refine ⟨C,e+r*2,fun d hd => ?_⟩
  obtain ⟨f,hf,he⟩ := C.pad hF (show e ≤ d-r*2 by omega)
  refine ⟨f * g^2,?_,?_,?_⟩
  · simpa only [Nat.sub_add_cancel (show r * 2 ≤ d by omega)] using hf.mul (hg.pow 2)
  · rw [Simple,map_mul,map_pow,he]
    exact ⟨C.z.asIdeal.mul_mem_right _ hz,transverse_mul hs hz
      (fun h => hn (C.z.2.isRadical ⟨2,h⟩))⟩
  · intro y hy ne D
    rw [map_mul,map_pow]
    exact (D.z.asIdeal^2).mul_mem_left _ (Ideal.pow_mem_pow
      ((D.mem hg hr).mp (hV ⟨hy,ne⟩)) _)

/-- The sum has the prescribed differential at each marked point,
since every other summand vanishes to order at least two there. -/
theorem simultaneous [CharZero k] [IsClosedImmersion j] {p : X ⟶ Spec (.of k)}
    [SmoothOfRelativeDimension (m+1) p] (hj : j ≫ projectiveStructure k n = p)
    (hM : M.Finite) (hc : ∀ y ∈ M, IsClosed {y}) :
    ∃ N : ℕ, ∀ d ≥ N, ∃ F : Poly k, F.IsHomogeneous d ∧
      ∀ x ∈ M, ∃ C : Coordinates j x, Simple C F := by
  classical
  letI := hM.fintype
  choose C n H using fun x : M => separate_mark (m := m) hj hM hc x.property
  refine ⟨Finset.univ.sup n,fun d hd => ?_⟩
  choose f hf hs hv using fun x : M => H x d ((Finset.le_sup (Finset.mem_univ _)).trans hd)
  refine ⟨∑ x, f x,IsHomogeneous.sum _ _ _ (fun x _ => hf x),?_⟩
  intro x hx
  let i : M := ⟨x,hx⟩
  refine ⟨C i,?_⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),Simple,map_add,map_sum]
  have hD : ∑ l ∈ Finset.univ.erase i, (C i).eval (f l) ∈ (C i).z.asIdeal ^ 2 := by
    refine Ideal.sum_mem _ (fun l hl => hv l x hx ?_ (C i))
    exact fun e => (Finset.mem_erase.mp hl).1 (Subtype.ext e.symm)
  exact ⟨(C i).z.asIdeal.add_mem (Ideal.pow_le_self (by decide : 2 ≠ 0) hD) (hs i).1,
    transverse_add (hs i).2 hD⟩

structure MarkedSystem (j : X ⟶ Proj G) (M : Set X) where
  I : Type
  [finite : Fintype I]
  d : ℕ
  hd : 0 < d
  fixed : Poly k
  terms : I → Poly k
  hom : fixed.IsHomogeneous d
  hom_terms : ∀ i, (terms i).IsHomogeneous d
  marked : ∀ x ∈ M, ∃ C : Coordinates j x, Simple C fixed
  double : ∀ i, ∀ x ∈ M, Double j x (terms i)
  away : ∀ x ∉ M, ∃ i, x ∉ locus j (terms i)

attribute [instance] MarkedSystem.finite

open TopologicalSpace in
theorem marked_system [CharZero k] [IsClosedImmersion j] [NoetherianSpace X]
    {p : X ⟶ Spec (.of k)} [SmoothOfRelativeDimension (m+1) p]
    (hj : j ≫ projectiveStructure k n = p) (hM : M.Finite)
    (hc : ∀ y ∈ M, IsClosed {y}) (D : ℕ) :
    ∃ B : MarkedSystem j M, D ≤ B.d := by
  classical
  obtain ⟨N,hN⟩ := simultaneous (m := m) hj hM hc
  choose e g hg he hv hn using fun x : (Mᶜ : Set X) =>
    separating j (marks_closed hM hc) (x := x.val) x.property
  let V (x) := (locus j (g x))ᶜ
  have ho (x) : IsOpen (V x) :=
    ((ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage j.continuous).isOpen_compl
  obtain ⟨s,hs⟩ := (NoetherianSpace.isCompact Mᶜ).elim_finite_subcover V ho
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hn _⟩)
  let d := (D+N+1) * ∏ x ∈ s, (e x * 2)
  have bd : D+N+1 ≤ d := Nat.le_mul_of_pos_right _ (Finset.prod_pos
    (fun i _ => Nat.mul_pos (he i) (by decide)))
  have hd : 0 < d := by omega
  have dvd (i : s) : e i * 2 ∣ d := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun x => e x * 2) i.property) _
  choose r hr using dvd
  have pos (i : s) : 0 < r i := Nat.pos_of_ne_zero fun eq =>
    hd.ne' ((hr i).trans (by rw [eq,mul_zero]))
  obtain ⟨F,hF,hS⟩ := hN d (by omega)
  refine ⟨{ I := s
            d := d
            hd := hd
            fixed := F
            terms := fun i => (g i ^ 2) ^ r i
            hom := hF
            hom_terms := fun i => (hr i).symm ▸ ((hg i).pow 2).pow (r i)
            marked := hS
            double := ?_
            away := ?_ },show D ≤ d by omega⟩
  · intro i x hx C
    rw [map_pow,map_pow]
    have H := Ideal.pow_mem_pow ((C.mem (hg i) (he i)).mp (hv i hx)) 2
    exact Ideal.pow_mem_of_mem _ H _ (pos i)
  · intro x hx
    obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp (hs hx)
    refine ⟨⟨i,hi⟩,?_⟩
    rw [mem_locus,Proj.basicOpen_pow _ _ _ (pos _),Proj.basicOpen_pow _ _ _ (by decide),
      ← mem_locus]
    exact hu

end
end ConjectureE.Hypersurface
