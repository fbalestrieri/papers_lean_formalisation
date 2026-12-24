import ConjectureE.Implicit.MonicMovement

/-! # Coordinate specialisation of a standard étale presentation -/

open Polynomial
namespace ConjectureE.Implicit.Deformation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace PlaneRoot
variable {R A : Type} [CommRing R] [CommRing A]

variable {B : Type} [CommRing B] [Algebra B A] (P : StandardEtalePresentation B A)
    (φ : B →+* R[X]) (a : A →+* R) (t : R)
    (ha : a.comp (algebraMap B A) = (evalRingHom t).comp φ)

include ha in
theorem evaluate (z : B[X]) :
    value t (a P.x) (z.map φ) = a (aeval P.x z) := by
  rw [value,coe_eval₂RingHom,eval₂_map,aeval_def,hom_eval₂,ha]

include ha in
theorem unramified : Nonempty (Difference (P.f.map φ) t (a P.x)) := by
  apply difference
  · rw [evaluate P φ a t ha,P.hasMap.1,map_zero]
  rw [derivative_map,evaluate P φ a t ha]
  exact (P.hasMap.isUnit_derivative_f P.P).map a

variable {T : Type} [CommRing T] (i : R →+* T)

def change := (mapRingHom i).comp φ

theorem change_equation : P.f.map (change φ i) = (P.f.map φ).map (mapRingHom i) := by
  rw [Polynomial.map_map]
  rfl

include ha in
theorem change_point :
    (i.comp a).comp (algebraMap B A) = (evalRingHom (i t)).comp (change φ i) := by
  rw [RingHom.comp_assoc,ha]
  apply RingHom.ext
  intro z
  change i (eval t (φ z)) = eval (i t) ((φ z).map i)
  rw [eval_map,eval₂_at_apply]

def change_difference (D : Difference (P.f.map φ) t (a P.x)) :
    Difference (P.f.map (change φ i)) (i t) ((i.comp a) P.x) where
  G := (D.map i).G
  H := (D.map i).H
  eqn := by rw [change_equation]; exact (D.map i).eqn
  unit := (D.map i).unit

theorem change_value (D : Difference (P.f.map φ) t (a P.x)) (v w : R) :
    value (i v) (i w) (change_difference P φ a t i D).G = i (value v w D.G) := by
  exact D.mapped_value i v w

variable {F : Type} [Field F] (e : R →+* F)
    (c : A →+* R) (v : R) (hc : c.comp (algebraMap B A) = (evalRingHom v).comp φ)
    (he : e.comp a = e.comp c) (hv : e t = e v)

include ha hc he hv in
theorem shrink :
    ∃ (d : R) (_ : e d ≠ 0),
      let j := algebraMap R (Localization.Away d)
      ∃ (D : Difference (P.f.map (change φ j)) (j t) ((j.comp a) P.x))
        (_ : Difference (P.f.map (change φ j)) (j v) ((j.comp c) P.x)),
        IsUnit (value (j v) ((j.comp c) P.x) D.G) := by
  obtain ⟨D⟩ := unramified P φ a t ha
  obtain ⟨E⟩ := unramified P φ c v hc
  let d := value v (c P.x) D.G
  have hd : e d ≠ 0 := by
    have H : e (value t (a P.x) D.G) = e d := by
      unfold d
      rw [← value_map,← value_map,hv,show e (a P.x) = e (c P.x) from DFunLike.congr_fun he _]
    rw [← H]
    exact (D.unit.map e).ne_zero
  let j := algebraMap R (Localization.Away d)
  refine ⟨d,hd,change_difference P φ a t j D,change_difference P φ c v j E,?_⟩
  change IsUnit (value (j v) (j (c P.x)) _)
  rw [change_value]
  exact IsLocalization.Away.algebraMap_isUnit d

end PlaneRoot

end
end ConjectureE.Implicit.Deformation
