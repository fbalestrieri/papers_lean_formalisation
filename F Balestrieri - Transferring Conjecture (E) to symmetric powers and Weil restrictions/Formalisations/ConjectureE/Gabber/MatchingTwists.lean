import ConjectureE.Gabber.NormalizeTwists

/-! # Matching two twisted bundles after taking finite sums -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

open scoped TensorProduct
variable {k : Type} [Field k] [Infinite k] (p : X ⟶ space k) [LocallyOfFiniteType p]
variable {m l : ℕ}

namespace Twisted

theorem iterated_basis {F : Twisted z W r} (h : (F.power n).HasBasis (m^n))
    (d : ℕ) : ((F.power d).power n).HasBasis ((m^d)^n) := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact HasBasis.power (F := scalars z W) (m := 1) ⟨scalar_standard _ _⟩ n
  | succ d ih =>
    rw [pow_succ,mul_pow]
    exact (ih.tensor h).of_iso ((F.power d).tensor_power F n)

theorem exchange_copies {F H : Twisted z W 1} {J : Twisted z W r} {i j t : ℕ}
    (h : ((H.tensor J).copies t).HasBasis i)
    (k : ((F.tensor J).copies t).HasBasis j) :
    Nonempty ((F.copies i).Iso (H.copies j)) := by
  obtain ⟨a⟩ := h
  obtain ⟨b⟩ := k
  let e := ((Iso.refl F).tensor a).trans (F.tensor_standard i)
  let g := ((Iso.refl H).tensor b).trans (H.tensor_standard j)
  exact ⟨e.symm.trans ((F.copies_tensor (H.tensor J) t).trans
    (((F.swap H J).copies t).trans ((H.copies_tensor (F.tensor J) t).symm.trans g)))⟩

include p in
/-- Multiplication by a common tensor factor of complementary weight
reduces the comparison to a question about ordinary projectives. -/
theorem match_copies {F H : Twisted z W 1} (hW : IsAffineOpen W) (hn : 0 < n)
    (hm : 0 < m) (hl : 0 < l) (hf : F.Bundle m) (hg : H.Bundle l)
    (hp : (F.power n).HasBasis (m^n)) (hq : (H.power n).HasBasis (l^n)) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i*m = j*l ∧ Nonempty ((F.copies i).Iso (H.copies j)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let J := H.power d
  have he : (H.tensor J).HasBasis (l*l^d) := by
    rw [mul_comm l (l^d),← pow_succ]
    exact hq.of_iso (H.comm J)
  have hk : ((F.tensor J).power (d+1)).HasBasis ((m*l^d)^(d+1)) := by
    rw [mul_pow]
    exact (hp.tensor (iterated_basis hq d)).of_iso (F.tensor_power J (d+1))
  have hr : d+1 ∣ 1+1*d := by rw [one_mul,add_comm]
  obtain ⟨i,hi,hu⟩ := (hf.tensor (hg.power d)).has_basis_copies p hW hn hr
    (mul_pos hm (pow_pos hl d)) hk
  exact ⟨(l*l^d)*i,i*(m*l^d),by positivity,by positivity,by ring,exchange_copies (he.copies i) hu⟩

end Twisted

end Twist

end
end ConjectureE.Gabber
