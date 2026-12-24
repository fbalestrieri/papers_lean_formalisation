import ConjectureE.Core.RationalChow
import ConjectureE.CurveMap.PrincipalFamily

/-! # From local divisor congruences to equal point classes modulo n -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ConjectureEGeometry.PrincipalOrders
open scoped Polynomial nonZeroDivisors
namespace ConjectureE.CurveMap
open Family ZeroCycle PrincipalBaseChange Chow ChowPrincipalNorm ChowFiniteOrder
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open scoped Classical
variable {k : Type} [Field k] {U Y : Scheme.{0}}

theorem coeff_division {A : Type} (z : FreeAbelianGroup A) (n : ℕ)
    (h : ∀ a, (n : ℤ) ∣ (FreeAbelianGroup.equivFinsupp A z) a) :
    ∃ c, z = n • c := by
  let e := FreeAbelianGroup.equivFinsupp A
  let g : A →₀ ℤ := (e z).mapRange (fun t => t / (n : ℤ)) (by simp)
  refine ⟨e.symm g,e.injective ?_⟩
  rw [map_nsmul,e.apply_symm_apply]
  apply Finsupp.ext
  intro a
  rw [Finsupp.smul_apply,nsmul_eq_mul]
  exact (Int.mul_ediv_cancel' (h a)).symm

variable [CharZero k] {C : Scheme.{0}} {D : Curve.{0}} (p : D.scheme ⟶ Spec (.of k)) [IsProper p]

theorem class_division (f : D.scheme.functionFieldˣ) (z z' : ZeroCycle D.scheme) (n : ℕ)
    (h : ∀ y : ClosedPoint D.scheme, (n : ℤ) ∣ order D y.val f +
      (FreeAbelianGroup.equivFinsupp _ z) y - (FreeAbelianGroup.equivFinsupp _ z') y) :
    ∃ c, CH0.mk p z - CH0.mk p z' = n • c := by
  obtain ⟨c,hc⟩ := coeff_division (principalDivisor D f + z - z') n (by
    intro y
    rw [map_sub,map_add,Finsupp.sub_apply,Finsupp.add_apply,principalDivisor_coeff]
    exact h y)
  have he := congrArg (CH0.mk p) hc
  rw [map_sub,map_add,principal_family,zero_add,map_nsmul] at he
  exact ⟨_,he⟩

omit [CharZero k] in
theorem section_coeff (x : RationalPoint p) (z : ClosedPoint D.scheme) :
    (FreeAbelianGroup.equivFinsupp _ (sectionCycle p x.val x.property)) z =
      if x.val (specPoint k).val = z.val then 1 else 0 := by
  rw [RationalPoint.section_point p x]
  let a := ZeroCycles.rationalClosedPoint p x.val x.property
  change FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of a) z = _
  rw [FreeAbelianGroup.toFinsupp_of,Finsupp.single_apply]
  apply if_congr _ rfl rfl
  rw [Subtype.ext_iff,show a.val = x.val (specPoint k).val from congrArg x.val (Subsingleton.elim _ _)]

def markedCoeff (v : C ⟶ U) (j : C ⟶ Y)
    (x : Spec (.of k) ⟶ U) (z : Y) : ℤ :=
  if ∃ b : Spec (.of k) ⟶ C, b ≫ v = x ∧ (b ≫ j) (specPoint k).val = z then 1 else 0

omit [CharZero k] in
theorem lifted_coeff (v : C ⟶ U) [Mono v] (j : C ⟶ D.scheme)
    (x : Spec (.of k) ⟶ U) (b : Spec (.of k) ⟶ C) (hb : b ≫ v = x)
    (h : (b ≫ j) ≫ p = 𝟙 _) (z : ClosedPoint D.scheme) :
    (FreeAbelianGroup.equivFinsupp _ (sectionCycle p (b ≫ j) h)) z = markedCoeff v j x z.val := by
  rw [section_coeff p ⟨_,h⟩,markedCoeff]
  apply if_congr _ rfl rfl
  exact ⟨fun e => ⟨b,hb,e⟩,fun ⟨d,hd,he⟩ => (cancel_mono v).mp (hd.trans hb.symm) ▸ he⟩

/-- Only the first marked point must be known to lie on the component.
If the second misses it, the divisor comparison forces n to divide 1. -/
theorem point_division (s : U ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) [IsProper q]
    (v : C ⟶ U) [Mono v] (j : C ⟶ D.scheme) (hp : j ≫ p = v ≫ s)
    (g : U ⟶ Y) (hg : g ≫ q = s) (d : D.scheme ⟶ Y)
    (hd : d ≫ q = p) (e : j ≫ d = v ≫ g) (x y : RationalPoint s)
    (b : Spec (.of k) ⟶ C) (hb : b ≫ v = x.val)
    (n : ℕ) (f : D.scheme.functionFieldˣ)
    (h : ∀ z : ClosedPoint D.scheme, (n : ℤ) ∣ order D z.val f +
      markedCoeff v j x.val z.val - markedCoeff v j y.val z.val) :
    ∃ c, RationalPoint.cls q (RationalPoint.image s q g hg x) -
      RationalPoint.cls q (RationalPoint.image s q g hg y) = n • c := by
  have hx : (b ≫ j) ≫ p = 𝟙 _ := by rw [Category.assoc,hp,← Category.assoc,hb,x.property]
  by_cases hy : ∃ a : Spec (.of k) ⟶ C, a ≫ v = y.val
  · obtain ⟨a,ha⟩ := hy
    have hy' : (a ≫ j) ≫ p = 𝟙 _ := by rw [Category.assoc,hp,← Category.assoc,ha,y.property]
    have div := class_division p f (sectionCycle p _ hx) (sectionCycle p _ hy') n (by
      intro z
      rw [lifted_coeff p v j _ b hb,lifted_coeff p v j _ a ha]
      exact h z)
    have h1 : RationalPoint.image s q g hg x = RationalPoint.image p q d hd ⟨_,hx⟩ := by
      apply Subtype.ext
      change x.val ≫ g = (b ≫ j) ≫ d
      rw [Category.assoc,e,← Category.assoc,hb]
    have h2 : RationalPoint.image s q g hg y = RationalPoint.image p q d hd ⟨_,hy'⟩ := by
      apply Subtype.ext
      change y.val ≫ g = (a ≫ j) ≫ d
      rw [Category.assoc,e,← Category.assoc,ha]
    rw [h1,h2]
    exact RationalPoint.push_division p q d hd _ _ n div
  obtain ⟨c,hc⟩ := class_division p f (sectionCycle p _ hx) 0 n (by
    intro z
    have hz : markedCoeff v j y.val z.val = 0 :=
      if_neg (fun ⟨a,ha,_⟩ => hy ⟨a,ha⟩)
    rw [lifted_coeff p v j _ b hb,map_zero,Finsupp.zero_apply,← hz]
    exact h z)
  have he := congrArg (CH0.degree p) hc
  rw [map_zero,sub_zero,CH0.degree_mk,degree_sectionCycle,map_nsmul,nsmul_eq_mul] at he
  let z := RationalPoint.cls q (RationalPoint.image s q g hg x) -
    RationalPoint.cls q (RationalPoint.image s q g hg y)
  exact ⟨CH0.degree p c • z,by rw [← Nat.cast_smul_eq_nsmul ℤ,← mul_smul,← he,one_smul]⟩

end
end ConjectureE.CurveMap
