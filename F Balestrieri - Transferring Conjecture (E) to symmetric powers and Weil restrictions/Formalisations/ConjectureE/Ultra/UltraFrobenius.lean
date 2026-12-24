import ConjectureE.Ultra.UltraPlaneBounds
import ConjectureE.Ultra.UltraIndependence

/-! # The pair of maps from a plane ring to its models -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane

def qPower (F S : Type) [Field F] [Finite F] [CommRing S] [Algebra F[X] S] : S →+* S :=
  letI : Algebra F S := ((base F S).comp C).toAlgebra
  letI := Fintype.ofFinite F
  (FiniteField.frobeniusAlgHom F S).toRingHom

theorem qPower_apply {F S : Type} [Field F] [Finite F] [CommRing S] [Algebra F[X] S]
    (z : S) : qPower F S z = z^(Nat.card F) := by
  letI := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  rfl

theorem qPower_C {F S : Type} [Field F] [Finite F] [CommRing S] [Algebra F[X] S]
    (a : F) : qPower F S (base F S (C a)) = base F S (C a) := by
  letI := Fintype.ofFinite F
  rw [qPower_apply,Nat.card_eq_fintype_card,← map_pow,← map_pow,FiniteField.pow_card]

end Plane
namespace Plane.Model

variable {ι : Type} {U : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)]
    {R : Type} [CommRing R] [Algebra (Product U F)[X] R]
    {b : PowerBasis (Product U F)[X] R} (M : Model U F b)

variable [∀ i, Finite (F i)]

def frob := map U (fun i => qPower (F i) (M.S i))

theorem frob_mk (v : ∀ i, M.S i) :
    M.frob (Ultra.mk U M.S v) = Ultra.mk U M.S (fun i => v i ^ (Nat.card (F i))) := by
  rw [frob,map_mk]
  exact congrArg (Ultra.mk U M.S) (funext fun i => qPower_apply _)

theorem frob_x : M.frob (M.f (x (Product U F) R)) = M.baseMap (qX U F) := by
  rw [M.f_x,M.frob_mk,baseMap,qX,map_mk]
  exact congrArg (Ultra.mk U M.S) (funext fun i => (map_pow (base (F i) (M.S i)) X _).symm)

theorem frob_constant [Algebra (Product U F) R] [IsScalarTower (Product U F) (Product U F)[X] R] :
    M.f.comp (algebraMap (Product U F) R) = (M.frob.comp M.f).comp (algebraMap (Product U F) R) := by
  apply RingHom.ext
  intro a
  obtain ⟨a,rfl⟩ := onto U F a
  rw [RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,← base_C,M.f_base,standard_C,
    map_mk,baseMap,map_mk,frob,map_mk]
  exact congrArg (Ultra.mk U M.S) (funext fun i => (qPower_C _).symm)

variable [CharZero (Product U F)]

theorem pair_injective : Function.Injective
    (eval₂RingHom (M.f.comp (base (Product U F) R)) ((M.frob.comp M.f) (x (Product U F) R))) := by
  have he : eval₂RingHom (M.f.comp (base (Product U F) R)) ((M.frob.comp M.f) (x (Product U F) R)) =
      M.baseMap.comp (eval₂RingHom (standard U F) (qX U F)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · change eval₂ _ _ (C a) = M.baseMap (eval₂ _ _ (C a))
      rw [eval₂_C,eval₂_C]
      exact M.f_base a
    change eval₂ _ _ X = M.baseMap (eval₂ _ _ X)
    rw [eval₂_X,eval₂_X]
    exact M.frob_x
  rw [he]
  exact M.base_injective.comp (qX_independent U F)

end Plane.Model
end
end ConjectureE.Ultra
