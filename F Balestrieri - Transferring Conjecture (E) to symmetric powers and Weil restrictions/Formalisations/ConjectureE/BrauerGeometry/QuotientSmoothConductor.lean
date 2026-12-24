import ConjectureE.BrauerGeometry.QuotientConductor

/-! # Descent of smoothness over the locus with a monic presentation -/

namespace ConjectureE.BrauerGeometry.Quotient
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3500

open Polynomial
variable {k R A B C T : Type} [Field k] [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [CommRing T]

variable [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    [Algebra.Smooth k B]
    (P : R[X]) (hp : P.Monic) (hd : 0 < P.natDegree) (f : AdjoinRoot P →ₐ[R] B)
    (hi : Function.Injective f) (d : R) (hs : ∀ b, ∃ a, f a = algebraMap R B d * b)

include hp hd hi hs in
theorem lift_monic [Algebra k T] [Nontrivial T] (I : Ideal T) (hI : I ^ 2 = ⊥)
    (a : R →ₐ[k] T ⧸ I) (ha : IsUnit (a d)) :
    ∃ v : R →ₐ[k] T, (Ideal.Quotient.mkₐ k I).comp v = a := by
  haveI : Nontrivial (T ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (fun e => by
    rw [e,pow_two,Ideal.top_mul] at hI
    exact top_ne_bot hI)
  obtain ⟨Q,hq,hdeg,eq⟩ := lifts_monic P hp hd I a.toRingHom
  let C := AdjoinRoot Q
  let J := I.map (algebraMap T C)
  have hJ : J ^ 2 = ⊥ := by dsimp [J]; rw [←Ideal.map_pow,hI,Ideal.map_bot]
  obtain ⟨g,hg⟩ := extend_root P f hi d hs ((reduce I Q).comp a.toRingHom)
    (ha.map (reduce I Q)) _ (reduce_root P I a.toRingHom Q eq)
  let b : B →ₐ[k] C ⧸ J := { g with
    commutes' c := by
      change g (algebraMap k B c) = _
      rw [IsScalarTower.algebraMap_apply k R B,hg]
      change reduce I Q (a (algebraMap k R c)) = _
      rw [a.commutes,← Ideal.Quotient.mk_algebraMap k I]
      change Ideal.Quotient.mk J (algebraMap T C (algebraMap k T c)) = _
      rw [← IsScalarTower.algebraMap_apply k T C,Ideal.Quotient.mk_algebraMap] }
  obtain ⟨w,hw⟩ := Algebra.FormallySmooth.comp_surjective k B J hJ b
  obtain ⟨l,hl⟩ := retraction hq hdeg
  apply descend_linear l hl I hI (w.comp (IsScalarTower.toAlgHom k R B)) a
  intro r
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (a r)
  refine ⟨t,ht,?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  change ((Ideal.Quotient.mkₐ k J).comp w) (algebraMap R B r) = _
  rw [hw]
  change g (algebraMap R B r) = _
  rw [hg]
  change reduce I Q (a r) = _
  rw [← ht]
  rfl

theorem lift_unit (I : Ideal T) (hI : I ^ 2 = ⊥) {t : T}
    (ht : IsUnit (Ideal.Quotient.mk I t)) : IsUnit t := by
  obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (↑ht.unit⁻¹ : T ⧸ I)
  have he : 1 - t*u ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,map_mul,hu,
      IsUnit.mul_val_inv,sub_self]
  have hb := Ideal.mul_mem_mul he he
  rw [←pow_two,hI,Ideal.mem_bot,←pow_two] at hb
  have hh := IsNilpotent.isUnit_one_sub (show IsNilpotent (1-t*u) from ⟨2,hb⟩)
  rw [sub_sub_cancel] at hh
  exact isUnit_of_mul_isUnit_left hh

include hp hd hi hs in
theorem smooth_conductor [Algebra.FiniteType k R] :
    Algebra.Smooth k (Localization.Away d) := by
  let L := Localization.Away d
  haveI : Algebra.FiniteType k L := Algebra.FiniteType.trans (R := k) (S := R) (A := L) inferInstance inferInstance
  haveI := Algebra.FinitePresentation.of_finiteType.mp (inferInstance : Algebra.FiniteType k L)
  refine ⟨Algebra.FormallySmooth.of_comp_surjective ?_,inferInstance⟩
  intro T _ _ I hI b
  cases subsingleton_or_nontrivial T with
  | inl h =>
    refine ⟨{
      toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_zero' := rfl
      map_add' _ _ := Subsingleton.elim _ _
      map_mul' _ _ := Subsingleton.elim _ _
      commutes' _ := Subsingleton.elim _ _ },AlgHom.ext (fun _ => Subsingleton.elim _ _)⟩
  | inr h =>
    let a := b.comp (IsScalarTower.toAlgHom k R L)
    have ha : IsUnit (a d) := (IsLocalization.Away.algebraMap_isUnit d (S := L)).map b
    obtain ⟨v,hv⟩ := lift_monic P hp hd f hi d hs I hI a ha
    have hu : IsUnit (v.toRingHom d) := by
      apply lift_unit I hI
      change IsUnit (((Ideal.Quotient.mkₐ k I).comp v) d)
      rwa [hv]
    let w : L →ₐ[k] T := { IsLocalization.Away.lift d (g := v.toRingHom) hu with
      commutes' x := by
        change IsLocalization.Away.lift d (g := v.toRingHom) hu (algebraMap k L x) = _
        rw [IsScalarTower.algebraMap_apply k R L,IsLocalization.Away.lift_eq]
        exact v.commutes x }
    refine ⟨w,IsLocalization.algHom_ext (Submonoid.powers d) (AlgHom.ext fun x => ?_)⟩
    change Ideal.Quotient.mk I (IsLocalization.Away.lift d (S := L) (g := v.toRingHom) hu
      (algebraMap R L x)) = _
    rw [IsLocalization.Away.lift_eq]
    exact DFunLike.congr_fun hv x

end
end ConjectureE.BrauerGeometry.Quotient
