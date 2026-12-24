import ConjectureE.Ultra.ClosedDivisibility

/-! # Passing from modified to ordinary local Chow groups in Lemma 3.5 -/

open AlgebraicGeometry CategoryTheory NumberField
namespace ConjectureE.Transfer
open ZeroCycle Adelic Lifting
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (.of k)) [IsProper p]

/-- Degree of ordinary pushforward from an extension. -/
theorem degree_transfer (F : Type) [Field F] [Algebra k F] [Module.Finite k F]
    (z : CH0 (structureMap F p)) :
    CH0.degree p (CH0.transfer p F (CH0.normDescends p F) z) =
      Module.finrank k F • CH0.degree (structureMap F p) z := by
  obtain ⟨a,rfl⟩ := CH0.mk_surjective _ z
  exact degree_norm F p a

private theorem complex_zero {Y : Scheme.{0}} (q : Y ⟶ Spec (.of ℂ)) [IsProper q]
    (hq : Variety q) {n : ℕ} (hn : 0 < n) (x : CH0 q) (hx : CH0.degree q x = 0) :
    ModN.mkQ n x = 0 := by
  haveI := hq.nonempty q
  haveI := hq.smooth
  haveI := hq.geometricallyIntegral
  obtain ⟨y,hy⟩ := point_algClosed q ℂ
  rw [← map_zero (ModN.mkQ (G := CH0 q) n)]
  apply Ultra.closed_degree q ⟨y,hy.trans (toBase_self ℂ)⟩ hn
  simp only [reduceMap_mkQ,hx,map_zero]

/-- A norm of degree zero comes from a degree-zero class over ℂ. -/
private theorem real_zero {Y : Scheme.{0}} (q : Y ⟶ Spec (.of ℝ)) [IsProper q]
    (hq : Variety q) {n : ℕ} (hn : 0 < n) (x : CH0 q) (hx : CH0.degree q x = 0)
    (h : CH0.ModNorm.quotient ℂ q x = 0) : ModN.mkQ n x = 0 := by
  have mem : x ∈ CH0.norms ℂ q := (QuotientAddGroup.eq_zero_iff _).mp h
  rw [CH0.norms_eq_transfer_range] at mem
  obtain ⟨z,rfl⟩ := mem
  rw [degree_transfer,Complex.finrank_real_complex,nsmul_eq_mul] at hx
  have hq' : Variety (structureMap ℂ q) := ProjectiveSpace.variety_extension q hq (toBase ℝ ℂ)
  have he := complex_zero _ hq' hn z (by omega)
  have h' := congrArg (reduceMap (dvd_refl n) (CH0.transfer q ℂ (CH0.normDescends q ℂ))) he
  rwa [reduceMap_mkQ,map_zero] at h'

variable [NumberField k]

theorem zero_of_quotient (hp : Variety p) (v : Place k)
    {n : ℕ} (hn : 0 < n) (x : CH0 (Adelic.over p v))
    (hx : CH0.degree _ x = 0) (h : quotient p v x = 0) : ModN.mkQ n x = 0 := by
  have hv : Variety (Adelic.over p v) :=
    ProjectiveSpace.variety_extension p hp (toBase k v.FieldAt)
  cases v with
  | finite u =>
    have he : x = 0 := h
    rw [he,map_zero]
  | real u hu => exact real_zero _ hv hn x hx h
  | complex u hu => exact complex_zero _ hv hn x hx

/-- For classes of the same degree, congruence in the modified group is
enough for congruence in the ordinary Chow group, even when n is even. -/
theorem ordinary_congruence (hp : Variety p) (v : Place k) {n : ℕ} (hn : 0 < n)
    (a b : CH0 (Adelic.over p v)) (hd : CH0.degree _ a = CH0.degree _ b)
    (h : ModN.mkQ n (quotient p v a) = ModN.mkQ n (quotient p v b)) :
    ModN.mkQ n a = ModN.mkQ n b := by
  haveI := hp.nonempty p
  have lift (x : CH0 (Adelic.over p v)) :
      (degrees p).Lifts v (quotient p v x) (CH0.degree _ x) := by
    obtain ⟨z,rfl⟩ := CH0.mk_surjective _ x
    exact localClass_lifts p v z
  have h0 := lifts_sub p v (lift a) (lift b)
  rw [hd,sub_self] at h0
  obtain ⟨w,hw,he⟩ := divide_zero p v hn _ h0 ((mkQ_eq_iff _ _ _).mp h)
  obtain ⟨z,hz,dz⟩ := representative p v w 0 hw
  let c := CH0.mk (Adelic.over p v) z
  have dc : CH0.degree _ c = 0 := dz
  have qc : quotient p v c = w := hz
  have e := zero_of_quotient p hp v hn (a - b - n • c)
    (by rw [map_sub,map_sub,hd,map_nsmul,dc,smul_zero,sub_self,sub_zero])
    (by rw [map_sub,map_sub,map_nsmul,qc,he,sub_self])
  rw [map_sub,map_sub,map_nsmul,smul_mod_zero (dvd_refl n),sub_zero] at e
  exact sub_eq_zero.mp e

end
end ConjectureE.Transfer
