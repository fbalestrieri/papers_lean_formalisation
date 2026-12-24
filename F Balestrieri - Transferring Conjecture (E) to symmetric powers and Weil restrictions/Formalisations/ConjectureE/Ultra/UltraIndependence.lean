import ConjectureE.Ultra.UltraPolynomials
import ConjectureE.Ultra.UltraValuation

/-! # Algebraic independence of the coordinate and its varying Frobenius image -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {ι : Type} (U : Ultrafilter ι) (F : ι → Type) [∀ i, Field (F i)]

def qX : Polys U F :=
  mk U (fun i => (F i)[X]) (fun i => X^(Nat.card (F i)))

theorem qX_ne : qX U F ≠ 0 :=
  (nonzero_iff U _).mpr (Eventually.of_forall fun _ => pow_ne_zero _ X_ne_zero)

variable [CharZero (Product U F)] [∀ i, Finite (F i)]

theorem qX_not_dvd {P : (Product U F)[X]} (hP : P ≠ 0) : ¬ qX U F ∣ standard U F P := by
  obtain ⟨Q,hQ,dQ,h⟩ := standard_coord U F P
  rintro ⟨a,ha⟩
  obtain ⟨a,rfl⟩ := onto U (fun i => (F i)[X]) a
  rw [hQ,qX,← map_mul,eq_iff] at ha
  obtain ⟨i,hi,hd,hn,hc⟩ := (ha.and (dQ.and ((h hP).and (large_card U F P.natDegree)))).exists
  have he : (X : (F i)[X])^(Nat.card (F i)) ∣ Q i := ⟨a i,hi⟩
  have hl := natDegree_le_of_dvd he hn
  rw [natDegree_X_pow] at hl
  exact hc.not_ge (hl.trans hd)

/-- No polynomial in the two coordinates survives as a relation when
the Frobenius exponents tend to infinity. -/
theorem qX_independent : Function.Injective (eval₂RingHom (standard U F) (qX U F)) := by
  let f := eval₂RingHom (standard U F) (qX U F)
  have he : f X = qX U F := eval₂_X ..
  apply (injective_iff_map_eq_zero _).mpr
  intro P
  change f P = 0 → P = 0
  induction P using Polynomial.recOnHorner with
  | M0 => exact fun _ => rfl
  | MC P a hP ha _ =>
    intro h
    rw [map_add,show f (C a) = standard U F a from eval₂_C ..] at h
    exfalso
    apply qX_not_dvd U F ha
    rw [← he,eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)]
    exact dvd_neg.mpr (_root_.map_dvd f (X_dvd_iff.mpr hP))
  | MX P hp ih =>
    intro h
    rw [map_mul,he] at h
    exact (hp (ih ((mul_eq_zero.mp h).resolve_right (qX_ne U F)))).elim

end
end ConjectureE.Ultra
