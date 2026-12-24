import ConjectureE.Implicit.MarkedMovement

/-! # Local orders of a specialised movement -/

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

namespace Movement
variable {b} (P : Movement b)
    {A : Type} [CommRing A] [IsLocalRing A] (f : S →+* A)
    {z : S} {h q u : A} {n : ℕ}

def At (b : PowerBasis R[X] S) (a : Mark R S) := ¬IsUnit (f a.L) ∧ ¬IsUnit (f (a.M b))

theorem start_unit (hw : IsUnit (f (scalar S P.w))) (hl : ¬IsUnit (f P.a.L))
    (hm : ¬IsUnit (f (P.a.M b))) : IsUnit (f P.B) := by
  have he := hw.mul (P.a.unit b f hl hm P.start.unit)
  rw [← map_mul] at he
  have e : scalar S P.w * P.start.G = P.B - P.a.L := by
    change _ = P.a.L + _ - P.a.L
    rw [add_sub_cancel_left]
  rw [e,map_sub] at he
  by_contra hn
  exact (show ¬IsUnit (f P.B - f P.a.L) from Ideal.sub_mem (IsLocalRing.maximalIdeal A) hn hl) he

theorem finish_dvd (hw : IsUnit (f (scalar S P.w))) (hl : ¬IsUnit (f P.c.L))
    (hm : ¬IsUnit (f (P.c.M b))) : IsUnit (f P.a.L) ∧ f P.c.L ∣ f P.B := by
  have hu := P.c.unit b f hl hm P.finish.unit
  have eq := congrArg f P.finish.relation
  rw [map_mul,map_mul] at eq
  have hd : f P.c.L ∣ f (P.c.M b) := by
    obtain ⟨v,hv⟩ := hu.dvd (a := 1)
    exact ⟨f P.finish.H * v,by rw [← mul_assoc,← eq,mul_assoc,← hv,mul_one]⟩
  have d : f P.c.L ∣ f P.B := by
    obtain ⟨r,s,e⟩ := P.c.difference b P.B
    rw [P.ev_B,map_zero,zero_add] at e
    rw [e,map_add,map_mul,map_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hd _)
  have he := hw.mul (P.c.unit b f hl hm P.unit)
  have ne : ¬IsUnit (f P.B) := fun h => hl (isUnit_of_dvd_unit d h)
  change ¬ IsUnit (f (P.a.L + scalar S P.w * P.start.G)) at ne
  rw [map_add,map_mul] at ne
  refine ⟨?_,d⟩
  by_contra hn
  have e : (f P.a.L + f (scalar S P.w) * f P.start.G) - f P.a.L ∈ IsLocalRing.maximalIdeal A :=
    Ideal.sub_mem _ ne hn
  rw [add_sub_cancel_left] at e
  exact e he

def localData (hw : IsUnit (f (scalar S P.w))) (hz : P.Good z)
    (e : h*u = f P.B * q^n)
    (r : ¬IsUnit (h * f P.a.L * f P.c.L) → IsUnit (u * f (P.W z))) :
    LocalData A n where
  L := f P.a.L
  M := f (P.a.M b)
  L' := f P.c.L
  M' := f (P.c.M b)
  B := f P.B
  D := f P.D
  H := h
  Q := q
  U := u
  W := f (P.W z)
  first := by rw [← map_mul,← map_mul,P.first]
  second := by
    have H (a : S) (ha : P.W z * a ∈ Ideal.span {P.B,P.D}) :
        f (P.W z) * f a ∈ Ideal.span {f P.B,f P.D} := by
      obtain ⟨u,v,eq⟩ := Ideal.mem_span_pair.mp ha
      apply Ideal.mem_span_pair.mpr
      exact ⟨f u,f v,by rw [← map_mul,← map_mul,← map_add,eq,map_mul]⟩
    exact ⟨H _ hz.1,H _ hz.2⟩
  move := e
  regular := r
  start := P.start_unit f hw
  finish := P.finish_dvd f hw

open scoped Classical in
theorem mark_order [IsDomain A] (hw : IsUnit (f (scalar S P.w))) (hz : P.Good z)
    (e : h*u = f P.B * q^n)
    (r : ¬IsUnit (h * f P.a.L * f P.c.L) → IsUnit (u * f (P.W z)))
    (v : A → ℤ) (mul : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (unit : ∀ a, IsUnit a → v a = 0)
    (hh : h ≠ 0) (hl : f P.a.L ≠ 0) (hn : 0 < n) :
    (n : ℤ) ∣ v h - v (f P.a.L) + (if At f b P.a then v (f P.a.L) else 0) -
      (if At f b P.c then v (f P.c.L) else 0) :=
  (P.localData f hw hz e r).order_formula v mul unit hh hl hn

end Movement
end Deformation
end
end ConjectureE.Implicit
