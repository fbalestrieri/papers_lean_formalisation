import ConjectureE.Core.DegreeCriteria
import ConjectureE.Adelic.NumberFieldLocalPoints

/-! # The exceptional places of the degree map, one prime at a time -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField
namespace ConjectureE
open ZeroCycle Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 290000
set_option maxRecDepth 3500

namespace Adelic
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} (q : X ⟶ space K)
    [IsProper q] {n m : ℕ}

theorem DegreeOutside.mul (hn : 0 < n) (a : DegreeOutside q n) (b : DegreeOutside q m) :
    DegreeOutside q (n*m) := by
  obtain ⟨S,hS,A⟩ := a
  obtain ⟨T,hT,B⟩ := b
  refine ⟨S ∪ T,hS.union hT,fun v hv => ?_⟩
  obtain ⟨h,ha⟩ := A v (fun e => hv (.inl e))
  obtain ⟨_,hb⟩ := B v (fun e => hv (.inr e))
  exact ⟨h,injective_degree_mul _ hn ha hb⟩

theorem outside_of_primes (h : Variety q)
    (prime : ∀ l, Nat.Prime l → DegreeOutside q l) (hn : 0 < n) :
    DegreeOutside q n := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one =>
    obtain ⟨S,hS,H⟩ := local_points_outside q h
    refine ⟨S,hS,fun v hv => ⟨(H v hv).1,fun x y _ => ?_⟩⟩
    obtain ⟨a,rfl⟩ : ∃ a : Local q v, ModN.mkQ 1 a = x := Submodule.Quotient.mk_surjective _ _
    obtain ⟨b,rfl⟩ : ∃ b : Local q v, ModN.mkQ 1 b = y := Submodule.Quotient.mk_surjective _ _
    exact (mkQ_eq_iff _ _ _).mpr ⟨_,(one_smul _ _).symm⟩
  | prime l hl => exact prime l hl
  | mul a b ha hb =>
    have H := Nat.pos_of_mul_pos_right hn
    exact DegreeOutside.mul q H (ha H) (hb (Nat.pos_of_mul_pos_left hn))

def BadNorm (n : ℕ) (v : Place K) := ¬CH0.ConstantNorms (Adelic.over q v) n

theorem local_norm_iff (v : Place K) (hv : v.isFin)
    (w : space v.FieldAt ⟶ localScheme q v) (hw : w ≫ Adelic.over q v = 𝟙 _) :
    Function.Injective (reduceMap (dvd_refl n) (deg q v hv)) ↔ CH0.ConstantNorms (Adelic.over q v) n := by
  have H := CH0.injective_iff_norms (Adelic.over q v) (n := n) w hw
  cases v with
  | finite v => exact H
  | real _ _ | complex _ _ => exact False.elim hv

theorem outside_iff_norms (h : Variety q) :
    DegreeOutside q n ↔ {v | BadNorm q n v}.Finite := by
  obtain ⟨B,hB,H⟩ := local_points_outside q h
  constructor
  · rintro ⟨S,hS,A⟩
    apply (hB.union hS).subset
    intro v hv
    by_contra ht
    obtain ⟨hfin,w,hw⟩ := H v (fun e => ht (.inl e))
    exact hv ((local_norm_iff q v hfin w hw).mp (A v (fun e => ht (.inr e))).choose_spec)
  · intro hn
    refine ⟨B ∪ {v | BadNorm q n v},hB.union hn,fun v hv => ?_⟩
    obtain ⟨hfin,w,hw⟩ := H v (fun e => hv (.inl e))
    refine ⟨hfin,(local_norm_iff q v hfin w hw).mpr ?_⟩
    by_contra e
    exact hv (.inr e)

theorem degree_comparison (h : Variety q) (out : DegreeOutside q n) :
    ∃ S : Set (Place K), S.Finite ∧ ∀ v ∉ S, ∃ hv : v.isFin,
      Nonempty (RationalPoint (Adelic.over q v)) ∧
        Function.Bijective (reduceMap (dvd_refl n) (deg q v hv)) := by
  obtain ⟨S,hS,H⟩ := good_of_degree q h out
  refine ⟨S,hS,fun v hv => ?_⟩
  obtain ⟨hfin,⟨w,hw⟩,inj⟩ := H v hv
  refine ⟨hfin,⟨w,hw⟩,inj,?_⟩
  have hs := CH0.degree_surjective (Adelic.over q v) n w hw
  cases v with
  | finite v => exact hs
  | real _ _ | complex _ _ => exact False.elim hfin

end Adelic

end
end ConjectureE
