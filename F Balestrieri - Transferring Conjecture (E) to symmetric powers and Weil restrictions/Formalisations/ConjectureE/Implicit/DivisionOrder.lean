import ConjectureE.Implicit.DivisionResidue
import ConjectureE.Implicit.ValuationOrder

/-! # The divisor congruence at every valuation of the function field -/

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
    [IsDomain O] [IsNoetherianRing O] [Ring.KrullDimLE 1 O]
    {L K : Type} [Field L] [Field K] [Algebra L K] [Algebra O K] [IsFractionRing O K]
    (f : E.A.B →+* L) (φ : S →+* K)
    (hc : φ.comp (scalar S (R := R)) = (algebraMap L K).comp (f.comp E.structureMap))
    (i : L →+* O) (hi : (algebraMap O K).comp i = algebraMap L K)
    (hw : f (E.structureMap P.w) ≠ 0) (hn : E.ratio f φ ≠ 0)

open LocalOrder
open scoped Classical

def contribution (a : Mark R S) : ℤ :=
  if Centre φ i ((f.comp E.structureMap).comp a.ev) then ord O (φ a.L) else 0

include hc hi hw hn in
theorem finite_order [Nontrivial S] (g : S →+* O) (hg : (algebraMap O K).comp g = φ) :
    ((m+1 : ℕ) : ℤ) ∣ ord O (E.ratio f φ) + E.contribution f φ i P.a -
      E.contribution f φ i P.c := by
  let j := algebraMap O K
  have he : g.comp (scalar S (R := R)) = i.comp (f.comp E.structureMap) := by
    apply RingHom.ext
    intro z
    apply IsFractionRing.injective O K
    rw [← RingHom.comp_apply,← RingHom.comp_apply (algebraMap O K),
      ← RingHom.comp_assoc,hg,hc,← RingHom.comp_assoc _ i,hi]
  have hw' : IsUnit (g (scalar S P.w)) := by
    rw [← RingHom.comp_apply,he]
    exact (isUnit_iff_ne_zero.mpr hw).map i
  have hn' : j (E.numerator (i.comp f) g) = E.numerator ((algebraMap L K).comp f) φ := by
    unfold numerator j
    rw [← RingHom.comp_apply,E.ev_comp,← RingHom.comp_assoc,hi,hg]
  obtain ⟨hh,ht⟩ := div_ne_zero_iff.mp hn
  have hl : φ P.a.L ≠ 0 ∧ φ (x R S ^ E.k) ^ (m+1) ≠ 0 := by
    rw [source,map_mul,map_pow,mul_ne_zero_iff] at ht
    exact ht
  have ha (z : S) : j (g z) = φ z := DFunLike.congr_fun hg z
  have hr := E.order (i.comp f) g (by rw [RingHom.comp_assoc]; exact he) hw'
    (fun z => ord O (j z))
    (fun x y hx hy => by
      dsimp only
      rw [map_mul]
      exact LocalOrder.mul O (fun e => hx (IsFractionRing.injective O K
        (e.trans (map_zero j).symm))) (fun e => hy (IsFractionRing.injective O K
        (e.trans (map_zero j).symm))))
    (unit O K)
    (fun hz => hh (by rw [← hn',hz,map_zero]))
    (fun hz => hl.1 (by rw [← ha,hz,map_zero]))
  have h1 := centre_iff b φ i P.a (f.comp E.structureMap) g hg he
  have h2 := centre_iff b φ i P.c (f.comp E.structureMap) g hg he
  simp only [hn',ha,← h1,← h2] at hr
  have ha' := (pow_ne_zero_iff (Nat.succ_ne_zero m)).mp hl.2
  rw [ratio,LocalOrder.div O hh ht,source,map_mul,map_pow,show line P.a.t S = P.a.L from rfl,LocalOrder.mul O hl.1 hl.2,
    LocalOrder.pow O ha']
  unfold contribution
  convert dvd_sub hr (dvd_mul_right ((m+1 : ℕ) : ℤ) (ord O (φ (x R S ^ E.k)))) using 1
  ring

include hc hi hw hn in
/-- The order of the quotient differs from the difference of the
two marked point contributions by a multiple of the modulus. -/
theorem divisor [Nontrivial S] [ValuationRing O] :
    ((m+1 : ℕ) : ℤ) ∣ ord O (E.ratio f φ) + E.contribution f φ i P.a -
      E.contribution f φ i P.c := by
  let V := LocalOrder.ring O K
  have hv (l : L) : algebraMap L K l ∈ V := ⟨i l,DFunLike.congr_fun hi l⟩
  by_cases ht : φ (x R S) ∈ V
  · have hc' (z : R) : φ (scalar S z) ∈ V := by
      rw [← RingHom.comp_apply,hc]
      exact hv _
    obtain ⟨g,hg⟩ := LocalOrder.lift O φ (Growth.finite_values b V φ hc' ht)
    exact E.finite_order f φ hc i hi hw hn g hg
  have h (u : S →+* L) : ¬Centre φ i u := by
    rintro ⟨g,hg,_⟩
    exact ht ⟨g (x R S),DFunLike.congr_fun hg _⟩
  simp [contribution,h,LocalOrder.regular O (E.regular f φ hc V hv ht)]

end Division

end Deformation
end
end ConjectureE.Implicit
