import ConjectureE.Adelic.DegreeZero

/-! # Effective and reduced effective zero-cycles

An effective zero-cycle is a sum of closed points with repetitions.
Reduced effective cycles use a finite set of points. Padding a signed
cycle by a multiple of an effective reference cycle makes its class
effective modulo any positive integer at every sufficiently large
degree in one arithmetic progression.
-/

open AlgebraicGeometry CategoryTheory
namespace ConjectureE.ZeroCycle
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k L : Type u} [Field k] [Field L] {X Y : Scheme.{u}}

def effective (X : Scheme.{u}) : AddSubmonoid (ZeroCycle X) :=
  AddSubmonoid.closure (Set.range point)

theorem effective_point (x : ClosedPoint X) : point x ∈ effective X :=
  AddSubmonoid.subset_closure ⟨x,rfl⟩

theorem signed_parts (z : ZeroCycle X) :
    ∃ a b : ZeroCycle X, a ∈ effective X ∧ b ∈ effective X ∧ z = a - b := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0,0,(effective X).zero_mem,(effective X).zero_mem,(sub_self _).symm⟩
  | of x => exact ⟨point x,0,effective_point x,(effective X).zero_mem,(sub_zero _).symm⟩
  | neg x hx =>
    obtain ⟨a,b,ha,hb,e⟩ := hx
    exact ⟨b,a,hb,ha,by rw [e, neg_sub]⟩
  | add z t hz ht =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hz
    obtain ⟨c,d,hc,hd,rfl⟩ := ht
    exact ⟨a+c,b+d,(effective X).add_mem ha hc,(effective X).add_mem hb hd,by abel⟩

theorem effective_push (f : X ⟶ Y) [LocallyOfFiniteType f] [JacobsonSpace Y]
    {z : ZeroCycle X} (hz : z ∈ effective X) : push f z ∈ effective Y := by
  induction hz using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨x,rfl⟩ := h
    rw [push_point]
    exact (effective Y).nsmul_mem (effective_point _) _
  | zero => rw [map_zero]; exact (effective Y).zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact (effective Y).add_mem ha hb

theorem fundamental_effective (A : Type u) [CommRing A] [IsArtinianRing A] :
    fundamental A ∈ effective (Spec (.of A)) := by
  unfold fundamental
  apply (effective (Spec (.of A))).sum_mem
  intro q _
  exact (effective (Spec (.of A))).nsmul_mem (effective_point _) _

variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]

theorem effective_nonneg {z : ZeroCycle X} (hz : z ∈ effective X) : 0 ≤ degree p z := by
  induction hz using AddSubmonoid.closure_induction with
  | mem _ h => obtain ⟨x,rfl⟩ := h; exact (degree_point_pos p x).le
  | zero => rw [map_zero]
  | add _ _ _ _ ha hb => rw [map_add]; exact add_nonneg ha hb

theorem effective_finite {A : Type u} [CommRing A] [Algebra k A] [Module.Finite k A]
    (x : Spec (.of A) ⟶ X) (hx : x ≫ p = toBase k A) :
    ofFiniteScheme p x hx ∈ effective X := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := IsArtinianRing.of_finite k A
  letI := finite_source_ft p x hx
  exact effective_push x (fundamental_effective A)

theorem effective_baseChange_point (L : Type u) [Field L] [Algebra k L] (x : ClosedPoint X) :
    baseChange L p (point x) ∈ effective (extended L p) := by
  rw [point, baseChange, FreeAbelianGroup.lift_apply_of]
  letI : Algebra k (X.residueField x.val) := (residueMap p x.val).toAlgebra
  letI : Module.Finite k (X.residueField x.val) := residueMap_finite p x
  unfold extendedPoint
  exact effective_finite _ _ _

/-- The extra degree can be taken to be n times the reference degree
times any sufficiently large integer. The multiple of n added may
depend on the original cycle. -/
theorem effective_padding {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (P : ZeroCycle X) (hP : P ∈ effective X) (dP : degree p P = r) (z : ZeroCycle X) :
    ∃ B : ℕ, ∀ h : ℕ, B ≤ h → ∃ w : ZeroCycle X,
      degree p w = ↑(r * h) ∧ z + n • w ∈ effective X := by
  obtain ⟨a,b,ha,hb,rfl⟩ := signed_parts z
  let d := (degree p b).toNat
  have eq : degree p b = d := (Int.toNat_of_nonneg (effective_nonneg p hb)).symm
  refine ⟨d,fun h hh => ⟨r • b + (h - d) • P, ?_, ?_⟩⟩
  · rw [map_add, map_nsmul, map_nsmul, eq, dP, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_sub hh]
    ring
  · have H : a - b + n • (r • b + (h - d) • P) =
        a + (n * r - 1) • b + n • ((h - d) • P) := by
      conv_lhs => rw [smul_add, ← mul_smul]
      have he : n * r = (n * r - 1) + 1 := by have := Nat.mul_pos hn hr; omega
      conv_lhs => rw [he, add_smul, one_smul]
      abel
    rw [H]
    exact (effective _).add_mem ((effective _).add_mem ha ((effective _).nsmul_mem hb _))
      ((effective _).nsmul_mem ((effective _).nsmul_mem hP _) _)

def reduced (Z : Finset (ClosedPoint X)) : ZeroCycle X := ∑ x ∈ Z, point x

end
end ConjectureE.ZeroCycle
