import ConjectureE.Implicit.PlaneDivision

/-! # Local equations after specialising at a valuation ring -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
namespace Deformation
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R[X] S] (b : PowerBasis R[X] S)

namespace Division
variable {b} {P : Movement b} {m : ℕ} {F : Type} [Field F] {a : R →+* F}
    (E : Division b P m a) {O : Type} [CommRing O] [IsLocalRing O]
    (f : E.A.B →+* O) (g : S →+* O)
    (hc : g.comp (scalar S (R := R)) = f.comp E.structureMap)

include hc in
theorem support (hz : ¬IsUnit (E.numerator f g * g P.a.L * g P.c.L)) :
    IsUnit (E.ev f g (U b m E.k E.D) * g (P.W E.Z)) := by
  let π := IsLocalRing.residue O
  let e := E.ev f g
  have he : (π.comp e).comp (constants (S := S) _) = (π.comp f).comp E.A.s := by
    rw [RingHom.comp_assoc,RingHom.comp_assoc,E.ev_coeff f g hc]
  have h := E.A.regular _ _ _ he
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  have hc' (z : S) : e (C z) = g z := DFunLike.congr_fun (E.ev_const f g) z
  have hn : (π.comp e) (loci b P.a.t m E.k E.D P.c.t) = 0 := by
    rw [RingHom.comp_apply,loci,map_mul e,map_mul e,hc',hc']
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hz
  specialize h hn
  rw [RingHom.comp_apply,unitFactor,map_mul,map_add,map_one,hc'] at h
  rw [Movement.W,map_add g,map_one]
  exact h

include hc in
open scoped Classical in
theorem order [Nontrivial S] [IsDomain O] (hw : IsUnit (g (scalar S P.w)))
    (v : O → ℤ) (mul : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (unit : ∀ a, IsUnit a → v a = 0)
    (hh : E.numerator f g ≠ 0) (hl : g P.a.L ≠ 0) :
    ((m+1 : ℕ) : ℤ) ∣ v (E.numerator f g) - v (g P.a.L) +
      (if Movement.At g b P.a then v (g P.a.L) else 0) -
      (if Movement.At g b P.c then v (g P.c.L) else 0) := by
  have he := E.A.evaluate _ _ (E.ev_coeff f g hc) le_rfl E.cost E.bound le_rfl
  rw [← RingHom.comp_apply (E.ev f g) C _,E.ev_const] at he
  exact P.mark_order g hw E.good he (E.support f g hc) v mul unit hh hl (Nat.succ_pos m)

end Division

variable {K L O : Type} [Field K] [Field L] [CommRing O] [IsLocalRing O] [Algebra O K]
    (φ : S →+* K) (i : L →+* O) (u : S →+* L)

/-- The map on the generic point extends over the valuation ring
and its closed fibre is the prescribed point. -/
def Centre : Prop := ∃ g : S →+* O, (algebraMap O K).comp g = φ ∧
  (IsLocalRing.residue O).comp g = ((IsLocalRing.residue O).comp i).comp u

theorem centre_iff [IsFractionRing O K] (a : Mark R S) (r : R →+* L)
    (g : S →+* O) (hg : (algebraMap O K).comp g = φ)
    (hc : g.comp (scalar S (R := R)) = i.comp r) :
    Centre φ i (r.comp a.ev) ↔ Movement.At g b a := by
  constructor
  · rintro ⟨e,he,h⟩
    have eq : e = g := RingHom.ext fun x => IsFractionRing.injective O K
      (DFunLike.congr_fun (he.trans hg.symm) x)
    subst e
    have hz (x : S) (hx : a.ev x = 0) : ¬ IsUnit (g x) := by
      apply (IsLocalRing.residue_eq_zero_iff _).mp
      rw [← RingHom.comp_apply,h]
      simp [hx]
    exact ⟨hz _ (a.vanishes b).1,hz _ (a.vanishes b).2⟩
  rintro ⟨hl,hm⟩
  refine ⟨g,hg,?_⟩
  have e := a.unique b ((IsLocalRing.residue O).comp g)
    ((IsLocalRing.residue_eq_zero_iff _).mpr hl) ((IsLocalRing.residue_eq_zero_iff _).mpr hm)
  rw [RingHom.comp_assoc (scalar S),hc] at e
  simpa only [RingHom.comp_assoc] using e

end Deformation
end
end ConjectureE.Implicit
