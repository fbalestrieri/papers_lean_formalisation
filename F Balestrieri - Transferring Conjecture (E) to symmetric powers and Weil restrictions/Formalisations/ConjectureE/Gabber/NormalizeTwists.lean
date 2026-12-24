import ConjectureE.Gabber.WindowCorrections
import ConjectureE.Gabber.LocalTwistedLines
import ConjectureE.Gabber.TwistedPowers
import ConjectureE.Gabber.OrdinaryBasis

/-! # Normalisation and free multiples of twisted bundles over an affine open -/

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

include p in
/-- Over an affine open one can choose a bundle with trivial tensor power. -/
theorem HasBundle.normalise (hW : IsAffineOpen W) (hn : 0 < n) (h : HasBundle z W) :
    ∃ (F : Twisted z W 1) (m : ℕ), 0 < m ∧ F.Bundle m ∧ (F.power n).HasBasis (m^n) := by
  let U := Window.ofAffine hW
  obtain ⟨F,m,hm,hF⟩ := h
  obtain ⟨E⟩ := (F.power n).ordinary (dvd_mul_left _ _) U.P U.inside
  obtain ⟨hf,hp,hr⟩ := E.bundle U.inside (hF.power n)
  let L := pack U.R E.obj
  obtain ⟨B,t,ht,hB,hfree⟩ := U.correct p L hr (pow_pos hm n) hn
  let K := U.model B.obj z
  have hb : (U.attached B.obj z).Bundle t := U.attached_bundle B.obj z hB
  haveI : Module.Finite U.R K.obj := B.fin
  haveI : Module.Projective U.R K.obj := B.proj
  haveI : Module.Free U.R (E.tensor (K.power n)).obj := by
    change Module.Free U.R (E.obj ⊗[U.R] (K.power n).obj)
    rw [K.power_obj]
    exact hfree
  refine ⟨F.tensor (U.attached B.obj z),m*t,mul_pos hm ht,hF.tensor hb,?_⟩
  rw [mul_pow]
  exact (Twisted.Ordinary.basis_of_free U (E.tensor (K.power n))
    ((hF.power n).tensor (hb.power n))).of_iso (F.tensor_power _ n)

include p in
theorem Twisted.Bundle.has_basis_copies {F : Twisted z W r} (hW : IsAffineOpen W)
    (hn : 0 < n) (hr : n ∣ r) (hm : 0 < m) (h : F.Bundle m)
    (htr : (F.power n).HasBasis (m^n)) : ∃ i : ℕ, 0 < i ∧ (F.copies i).HasBasis (i*m) := by
  let U := Window.ofAffine hW
  obtain ⟨E⟩ := F.ordinary hr U.P U.inside
  obtain ⟨hf,hp,hd⟩ := E.bundle U.inside h
  let L := pack U.R E.obj
  have hfree := (E.power n).free U.inside htr
  rw [E.power_obj] at hfree
  obtain ⟨i,hi,he⟩ := U.make_free p L hd hm hn hfree
  haveI : Module.Free U.R (E.copies i).obj := he
  exact ⟨i,hi,Twisted.Ordinary.basis_of_free U (E.copies i) (h.copies i)⟩

end Twist

end
end ConjectureE.Gabber
