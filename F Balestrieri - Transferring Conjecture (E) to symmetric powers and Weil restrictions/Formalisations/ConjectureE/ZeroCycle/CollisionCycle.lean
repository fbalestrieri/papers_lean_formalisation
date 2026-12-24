import ConjectureE.ZeroCycle.Effective

/-! # Recovering an effective cycle from bounds on the local lengths -/

open AlgebraicGeometry CategoryTheory
namespace ConjectureE.ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {F A : Type} [Field F] [CommRing A] [Algebra F A] [Module.Finite F A]
    {X : Scheme.{0}} (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p]

open FreeAbelianGroup (coeff)

def count (z : ZeroCycle X) (x : ClosedPoint X) := (coeff x z).toNat

theorem coeff_point [DecidableEq (ClosedPoint X)] (x y : ClosedPoint X) :
    coeff x (point y) = if y = x then 1 else 0 := by
  change FreeAbelianGroup.toFinsupp (.of y) x = _
  rw [FreeAbelianGroup.toFinsupp_of, Finsupp.single_apply]

theorem coeff_nonneg {z : ZeroCycle X} (hz : z ∈ effective X) (x : ClosedPoint X) :
    0 ≤ coeff x z := by
  classical
  induction hz using AddSubmonoid.closure_induction with
  | mem _ h => obtain ⟨y,rfl⟩ := h; rw [coeff_point]; split <;> simp
  | zero => rw [map_zero]
  | add _ _ _ _ ha hb => rw [map_add]; exact add_nonneg ha hb

theorem sum_support (z : ZeroCycle X) :
    ∑ x ∈ z.support, coeff x z • point x = z :=
  Finsupp.toFreeAbelianGroup_toFinsupp z

theorem sum_count {z : ZeroCycle X} (hz : z ∈ effective X) :
    ∑ x ∈ z.support, count z x • point x = z := by
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (sum_support z)
  rw [count, ← Int.toNat_of_nonneg (coeff_nonneg hz x), Int.toNat_natCast, natCast_zsmul]

theorem degree_rigid {z w : ZeroCycle X}
    (hdeg : degree p z = degree p w) (h : ∀ x, coeff x z ≤ coeff x w) : z = w := by
  let d := w - z
  have hd : degree p d = 0 := by rw [show d = _ from rfl, map_sub, hdeg, sub_self]
  have hn (x) : 0 ≤ coeff x d := by rw [show d = _ from rfl, map_sub]; exact sub_nonneg.mpr (h x)
  have he := (congrArg (degree p) (sum_support d)).trans hd
  rw [map_sum] at he
  simp only [map_zsmul, zsmul_eq_mul] at he
  have zero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => mul_nonneg (hn x) (degree_point_pos p x).le)).mp he
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← sum_support (w-z)]
  exact Finset.sum_eq_zero fun x hx => by
    have eq := (mul_eq_zero.mp (zero x hx)).resolve_right (degree_point_pos p x).ne'
    exact (FreeAbelianGroup.mem_support_iff _ _ |>.mp hx eq).elim

theorem degree_local (q : PrimeSpectrum A) (hq : IsClosed {q}) :
    let T := Localization.AtPrime q.asIdeal
    degree (toBase F A) ((Module.length T T).toNat • point ⟨q,hq⟩) =
      (Module.finrank F T : ℤ) := by
  intro T
  haveI := IsArtinianRing.of_finite F A
  haveI : Module.Finite F T :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom F A T).toLinearMap
      (IsArtinianRing.localization_surjective q.asIdeal.primeCompl T)
  rw [map_nsmul, degree_affine_point, nsmul_eq_mul, local_finrank F T, Nat.cast_mul]

theorem coeff_at_image (a : Spec (.of A) ⟶ X) (ha : a ≫ p = toBase F A)
    (q : PrimeSpectrum A) (x : ClosedPoint X) (hx : a q = x.val) :
    (Module.finrank F (Localization.AtPrime q.asIdeal) : ℤ) ≤
      coeff x (ofFiniteScheme p a ha) * degree p (point x) := by
  classical
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := finite_source_ft p a ha
  letI := IsArtinianRing.of_finite F A
  letI := Fintype.ofFinite (PrimeSpectrum A)
  let c (r : PrimeSpectrum A) : ClosedPoint (Spec (.of A)) :=
    ⟨r,(PrimeSpectrum.isClosed_singleton_iff_isMaximal r).mpr
      (IsArtinianRing.isMaximal_of_isPrime r.asIdeal)⟩
  let z (r : PrimeSpectrum A) := (Module.length (Localization.AtPrime r.asIdeal)
    (Localization.AtPrime r.asIdeal)).toNat • point (c r)
  have eq : degree p (push a (z q)) = (Module.finrank F (Localization.AtPrime q.asIdeal) : ℤ) := by
    rw [degree_push,ha]
    exact degree_local q (c q).property
  have single : coeff x (push a (z q)) * degree p (point x) = degree p (push a (z q)) := by
    have he : (⟨a (c q).val,a.closePoints_subset_preimage_closedPoints (c q).property⟩ :
        ClosedPoint X) = x := Subtype.ext hx
    simp only [z,map_nsmul,push_point,he,coeff_point,if_true,nsmul_eq_mul,mul_one,mul_assoc]
  rw [← eq, ← single]
  apply mul_le_mul_of_nonneg_right _ (degree_point_pos p x).le
  change coeff x (push a (z q)) ≤ coeff x (push a (∑ r, z r))
  rw [map_sum, map_sum]
  exact Finset.single_le_sum (fun r _ => coeff_nonneg (effective_push a
    ((effective _).nsmul_mem (effective_point (c r)) _)) x) (Finset.mem_univ q)

theorem recover_of_bounds {z : ZeroCycle X} (hz : z ∈ effective X)
    (a : Spec (.of A) ⟶ X) (ha : a ≫ p = toBase F A)
    (hdeg : degree p z = (Module.finrank F A : ℤ))
    (bounds : ∀ x ∈ z.support, ∃ q : PrimeSpectrum A, a q = x.val ∧
      count z x * fieldDegree (residueMap p x.val) ≤
        Module.finrank F (Localization.AtPrime q.asIdeal)) :
    ofFiniteScheme p a ha = z := by
  symm
  apply degree_rigid p (hdeg.trans (degree_ofFiniteScheme p a ha).symm)
  intro x
  by_cases hx : x ∈ z.support
  · obtain ⟨q,hq,bound⟩ := bounds x hx
    apply le_of_mul_le_mul_right _ (degree_point_pos p x)
    refine le_trans ?_ (coeff_at_image p a ha q x hq)
    rw [degree_point, ← Int.toNat_of_nonneg (coeff_nonneg hz x)]
    exact_mod_cast bound
  · rw [(FreeAbelianGroup.notMem_support_iff _ _).mp hx]
    exact coeff_nonneg (effective_finite p a ha) _

end
end ConjectureE.ZeroCycle
