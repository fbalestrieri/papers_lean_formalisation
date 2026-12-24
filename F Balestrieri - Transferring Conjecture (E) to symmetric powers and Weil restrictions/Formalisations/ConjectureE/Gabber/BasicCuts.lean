import ConjectureE.Gabber.PrincipalCuts

/-! # Cutting an affine test by a function on its base -/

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

open OpenPair
namespace Principal
variable {z : Representative (space R) n} {W : (space R).Opens}

abbrev basic (x : R) : (space R).Opens := PrimeSpectrum.basicOpen x

theorem affine (x : R) : IsAffineOpen (basic x) :=
  IsAffineOpen.Spec_basicOpen (R := .of R) x

theorem mul (x y : R) : basic (x*y) = basic x ⊓ basic y := PrimeSpectrum.basicOpen_mul x y

theorem inter_affine (x y : R) : IsAffineOpen (basic x ⊓ basic y) :=
  mul x y ▸ affine (x*y)

def coord (a : Point z W) : R →+* a.R := (Spec.preimage a.P.map).hom

theorem spec_coord (a : Point z W) : spec (coord a) = a.P.map := Spec.map_preimage _

theorem coord_nat {a b : Point z W} (f : Arrow a b) :
    f.hom.comp (coord a) = coord b := by
  have he : CommRingCat.ofHom (f.hom.comp (coord a)) = CommRingCat.ofHom (coord b) :=
    Spec.map_injective (by
      change spec (f.hom.comp (coord a)) = spec (coord b)
      rw [← spec_comp,spec_coord,spec_coord]
      exact f.base.comm)
  exact congrArg CommRingCat.Hom.hom he

theorem coord_unit {x : R} (a : Point z (basic x)) : IsUnit (coord a x) := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra hn
  obtain ⟨p,hp,he⟩ := Ideal.exists_le_maximal _ hn
  let t : PrimeSpectrum a.R := ⟨p,hp.isPrime⟩
  have h := a.inside t
  rw [← spec_coord] at h
  exact h (he (Ideal.subset_span (Set.mem_singleton _)))

def cut (z : Representative (space R) n) (W : (space R).Opens) (x : R) :
    Cut z W (basic x) where
  x a := coord a x
  nat f := DFunLike.congr_fun (coord_nat f) x
  inside a := by
    intro t
    change (spec (algebraMap a.R (Left (coord a x))) ≫ a.P.map) t ∈ basic x
    rw [← spec_coord,Scheme.Hom.comp_apply]
    have h : PrimeSpectrum.comap (algebraMap a.R (Left (coord a x))) t ∈
        PrimeSpectrum.basicOpen (coord a x) := by
      change _ ∈ (PrimeSpectrum.basicOpen (coord a x) : Set (PrimeSpectrum a.R))
      rw [← PrimeSpectrum.localization_away_comap_range (Left (coord a x))]
      exact ⟨t,rfl⟩
    exact h

theorem cut_unit (x y : R) (a : Point z (basic (x+y))) :
    IsUnit ((cut z _ x).x a + (cut z _ y).x a) := by
  change IsUnit (coord a x + coord a y)
  rw [← map_add]
  exact coord_unit a

end Principal

end Twist

end
end ConjectureE.Gabber
