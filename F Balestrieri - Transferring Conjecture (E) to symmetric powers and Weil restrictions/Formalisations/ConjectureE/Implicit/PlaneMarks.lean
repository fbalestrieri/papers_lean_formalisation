import ConjectureE.Implicit.LocalMultiplicity

/-! # Marked sections on a plane curve -/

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

/-- A section of a monogenic plane algebra. -/
structure Mark (R S : Type) [CommRing R] [CommRing S] [Algebra R[X] S] where
  ev : S →+* R
  comm : ev.comp (scalar S (R := R)) = RingHom.id R

namespace Mark
variable (a : Mark R S)

def t := a.ev (x R S)
def s := a.ev b.gen
def L := line a.t S
def M := b.gen - scalar S (a.s b)

theorem scalar_ev (r : R) : a.ev (scalar S r) = r := DFunLike.congr_fun a.comm r

theorem vanishes : a.ev a.L = 0 ∧ a.ev (a.M b) = 0 := by
  simp only [L,M,line,map_sub,scalar_ev,t,s,sub_self,and_self]

theorem differences (z : S) :
    z - scalar S (a.ev z) ∈ Ideal.span {a.L,a.M b} := by
  let J := Ideal.span {a.L,a.M b}
  let q := Ideal.Quotient.mk J
  let e := (scalar S (R := R)).comp a.ev
  have hx : q (x R S) = q (e (x R S)) := by
    rw [← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hy : q b.gen = q (e b.gen) := by
    rw [← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hc : q.comp (base R S) = (q.comp e).comp (base R S) := by
    apply Polynomial.ringHom_ext
    · intro r
      change q (scalar S r) = q (scalar S (a.ev (scalar S r)))
      rw [scalar_ev]
    exact hx
  have eq : q z = q (e z) := by
    rw [← expand b z,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [b.basis_eq_pow,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,hy]
    exact congrArg (· * _) (DFunLike.congr_fun hc _)
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_sub q z (e z)).trans (sub_eq_zero.mpr eq))

theorem difference (z : S) :
    ∃ r s : S, z = scalar S (a.ev z) + (r * a.L + s * a.M b) := by
  obtain ⟨r,s,e⟩ := Ideal.mem_span_pair.mp (a.differences b z)
  exact ⟨r,s,by rw [e,add_sub_cancel]⟩

theorem unique {T : Type} [CommRing T] (f : S →+* T) (hl : f a.L = 0)
    (hm : f (a.M b) = 0) : f = (f.comp (scalar S (R := R))).comp a.ev := by
  apply RingHom.ext
  intro z
  obtain ⟨r,s,e⟩ := a.difference b z
  conv_lhs => rw [e,map_add,map_add,map_mul,map_mul,hl,hm,mul_zero,mul_zero,add_zero,add_zero]
  rfl

theorem unit {T : Type} [CommRing T] [IsLocalRing T] (f : S →+* T) (hl : ¬IsUnit (f a.L))
    (hm : ¬IsUnit (f (a.M b))) {z : S} (hz : IsUnit (a.ev z)) : IsUnit (f z) := by
  obtain ⟨r,s,e⟩ := a.difference b z
  have h : f (r * a.L + s * a.M b) ∈ IsLocalRing.maximalIdeal T := by
    rw [map_add,map_mul,map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hl) (Ideal.mul_mem_left _ _ hm)
  by_contra hn
  have he : f z - f (r * a.L + s * a.M b) ∈ IsLocalRing.maximalIdeal T :=
    Ideal.sub_mem _ hn h
  have he' : z - (r * a.L + s * a.M b) = scalar S (a.ev z) := by
    conv_lhs => rw [e,add_sub_cancel_right]
  rw [← map_sub,he'] at he
  exact he ((hz.map (scalar S (R := R))).map f)

end Mark

/-- At each marked section we use an equation expressing the vertical
difference as a multiple of the horizontal difference after localising. -/
structure UnramifiedMark (a : Mark R S) where
  G : S
  H : S
  relation : a.M b * G = a.L * H
  unit : IsUnit (a.ev G)

end Deformation
end
end ConjectureE.Implicit
