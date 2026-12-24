import Transfer.ExteriorSlice

/-!
# Exterior products of integral zero-cycles

At a closed point of a product the weight is the product of the weights at
its images. Characteristic zero ensures that the tensor products of the
residue fields are reduced. The binary slice calculation proves this formula
is the usual product with the closed point on each complementary factor.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ProjectiveWeil
open ConjectureEGeometry.ZeroCycles (imagePoint)
open FreeAbelianGroup (coeff)
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I k : Type} [Field k] [CharZero k] {X : I → Scheme.{0}} {Y : Scheme.{0}}
    {p : ∀ i, X i ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    [∀ i, IsProper (p i)] [IsProper q]

/-- Equality can be tested after choosing an algebraic closure, since
every closed point admits an embedding of its residue field. -/
theorem ext_value (q : Y ⟶ Spec (.of k)) [IsProper q]
    (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    {z z' : ZeroCycle Y} (h : ∀ x : Points q Ω, value z x.val = value z' x.val) : z = z' := by
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro u
  obtain ⟨x,rfl⟩ := (geometric q Ω).onto u
  exact ((value_closed q z x).symm.trans (h x)).trans (value_closed q z' x)

namespace SchemeProduct

variable (D : SchemeProduct p q)

omit [CharZero k] in
theorem proj_proper (i : I) : IsProper (D.proj i).val := by
  haveI : IsProper ((D.proj i).val ≫ p i) := by rw [(D.proj i).property]; infer_instance
  exact IsProper.of_comp _ (p i)

attribute [local instance] proj_proper

variable [Fintype I] (z : ∀ i, ZeroCycle (X i))

def weight (x : ClosedPoint Y) : ℤ :=
  ∏ i, coeff (imagePoint (D.proj i).val x) (z i)

theorem weight_support : Function.HasFiniteSupport (D.weight z) := by
  classical
  let Ω := AlgebraicClosure k
  let H := geometric q Ω
  let e (x : ClosedPoint Y) := Classical.choose (H.onto x)
  have he (x : ClosedPoint Y) : H.proj (e x) = x := Classical.choose_spec (H.onto x)
  let f (x : ClosedPoint Y) := D.coordinates (ZeroCycle.toBase k Ω) (e x)
  have hfi : Function.Injective f :=
    (D.coordinates _).injective.comp (Function.LeftInverse.injective he)
  let S (i : I) := (geometric (p i) Ω).finite_support (z i)
  apply Set.Finite.subset ((Finset.finite_toSet (Fintype.piFinset
    fun i => Set.Finite.toFinset (S i))).preimage hfi.injOn)
  intro x hx
  refine Fintype.mem_piFinset.mpr fun i => Set.Finite.mem_toFinset _ |>.mpr ?_
  have h : (geometric (p i) Ω).proj (f x i) = imagePoint (D.proj i).val x :=
    congrArg (imagePoint (D.proj i).val) (he x)
  change coeff ((geometric (p i) Ω).proj (f x i)) (z i) ≠ 0
  rw [h]
  exact fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ i) h0)

/-- Exterior product on signed cycles of a finite family. -/
def exterior : ZeroCycle Y :=
  (FreeAbelianGroup.equivFinsupp _).symm (Finsupp.ofSupportFinite _ (D.weight_support z))

theorem coeff_exterior (x : ClosedPoint Y) :
    coeff x (D.exterior z) = ∏ i, coeff (imagePoint (D.proj i).val x) (z i) := by
  change FreeAbelianGroup.equivFinsupp _ (D.exterior z) x = _
  rw [exterior,AddEquiv.apply_symm_apply,Finsupp.ofSupportFinite_coe]
  rfl

theorem value_exterior {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    (x : Points q Ω) :
    value (D.exterior z) x.val = ∏ i, value (z i) (x.val ≫ (D.proj i).val) := by
  rw [value_closed q _ x,D.coeff_exterior]
  exact Finset.prod_congr rfl fun i _ =>
    (value_closed (p i) _ (overComp x (D.proj i))).symm

variable [DecidableEq I] (i : I) {Z : Scheme.{0}} {r : Z ⟶ Spec (.of k)} [IsProper r]
    (E : SchemeProduct (fun j : {j // j ≠ i} => p j.val) r)

omit [CharZero k] [Fintype I] [DecidableEq I] [∀ i, IsProper (p i)] in
theorem other_proper : IsProper (D.other i E).val := by
  haveI : IsProper ((D.other i E).val ≫ r) := by rw [(D.other i E).property]; infer_instance
  exact IsProper.of_comp _ r

attribute [local instance] other_proper

/-- View the whole exterior product as the binary product of one entry
and the exterior product of the remaining entries. -/
theorem exterior_split [JacobsonSpace Y] :
    D.exterior z = Exterior.binary (D.split i E) (z i) (E.exterior fun j => z j.val) := by
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro x
  change coeff x _ = coeff x _
  rw [D.coeff_exterior,Exterior.coeff_binary,E.coeff_exterior,Fintype.prod_eq_mul_prod_compl i]
  apply congrArg (_ * ·)
  rw [Finset.prod_subtype (p := fun j => j ≠ i) _ (by simp)]
  refine Finset.prod_congr rfl fun j _ => ?_
  apply congrArg (fun w => coeff w _)
  apply Subtype.ext
  exact congrArg (fun g : Y ⟶ X j.val => g x.val) (D.other_proj i E j).symm

end SchemeProduct
end ConjectureE.Transfer.Weil
