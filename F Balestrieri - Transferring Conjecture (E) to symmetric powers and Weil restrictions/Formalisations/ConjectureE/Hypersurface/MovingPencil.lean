import ConjectureE.Hypersurface.MovingFamily

/-! # A pencil containing the two marked sections -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hypersurface
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "G" => projGrading k n
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension

open ZeroCycle
open RationalPoint (centre)
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {K : Type} [Field K] {D : Scheme.{0}} {i : D ⟶ X}
    {b : Spec (.of K) ⟶ X} {o : RationalPoint p}

theorem sp_id : sp (RingHom.id A) = 𝟙 _ := Spec.map_id _

theorem field_vanishing {c : k →+* K} {v : Fin (n+1) → K} {l : Fin (n+1)} {h : v l = 1}
    (hv : b ≫ j = affinePoint c v l h)
    {F : Poly k} (hF : F.IsHomogeneous d) (hd : 0 < d) :
    b (IsLocalRing.closedPoint K) ∈ locus j F ↔ eval₂Hom c v F = 0 := by
  rw [mem_locus]
  change (IsLocalRing.closedPoint K) ∉ (b ≫ j) ⁻¹ᵁ Proj.basicOpen G F ↔ _
  rw [hv,affinePoint_homogeneous c v l h hd hF,PrimeSpectrum.mem_basicOpen,not_not]
  change _ ∈ IsLocalRing.maximalIdeal K ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot]

theorem fixed_coordinates (j : X ⟶ Proj G)
    (hj : j ≫ projectiveStructure k n = p) (o : RationalPoint p) :
    ∃ (a : Fin (n+1) → k) (l : Fin (n+1)) (h : a l = 1),
      o.val ≫ j = affinePoint (RingHom.id k) a l h :=
  exists_coordinates _ _ (by rw [Category.assoc,hj,o.property]; exact sp_id.symm)

theorem separate_coordinates [Mono j] (hd : 0 < d)
    {a : Fin (n+1) → k} {l : Fin (n+1)} {h : a l = 1}
    (ha : o.val ≫ j = affinePoint (RingHom.id k) a l h)
    {c : k →+* K} {v : Fin (n+1) → K} {l' : Fin (n+1)} {h' : v l' = 1}
    (hv : b ≫ j = affinePoint c v l' h')
    (hne : b (IsLocalRing.closedPoint K) ≠ centre o) :
    ∃ B : Poly k, B.IsHomogeneous d ∧ eval₂Hom (RingHom.id k) a B = 0 ∧
        eval₂Hom c v B ≠ 0 := by
  obtain ⟨r,hr⟩ : ∃ r, v r ≠ v l * c (a r) := by
    by_contra! hV
    have e : sp c ≫ o.val = b := by
      rw [← cancel_mono j,Category.assoc,ha,sp,affinePoint_natural,RingHom.comp_id,hv]
      exact affinePoint_scaled c _ _ (v l) hV _ _ _ _
    apply hne
    rw [← e,Scheme.Hom.comp_apply]
    exact congrArg o.val (Subsingleton.elim _ _)
  let L : Poly k := MvPolynomial.X r - C (a r) * MvPolynomial.X l
  have hL : L.IsHomogeneous 1 := (isHomogeneous_X _ _).sub (by
    simpa using (isHomogeneous_C _ (a r)).mul (isHomogeneous_X k l))
  refine ⟨L^d,by simpa using hL.pow d,?_,?_⟩
  · simp [L,h,zero_pow hd.ne']
  · rw [map_pow]
    apply pow_ne_zero
    simpa [L,mul_comm] using sub_ne_zero.mpr hr

namespace Moving

theorem local_coordinates (H : Moving j o b i m) :
    ∃ (U : Moving j o b i m) (c : k →+* U.R) (v : Fin (n+1) → U.R) (l : Fin (n+1)) (h : v l = 1),
      U.v ≫ j = affinePoint c v l h := by
  obtain ⟨C,hC⟩ := coordinate_cover (H.v ≫ j)
  obtain ⟨r,z,hz⟩ := C.openCover.exists_eq (H.e (IsLocalRing.closedPoint K))
  obtain ⟨c,v,l,h,he⟩ := hC r
  obtain ⟨e,he'⟩ := field_open_lift (b := H.e) (f := C.f r) ⟨z,hz⟩
  refine ⟨H.shrink _ (C.f r) e he',c,v,l,h,?_⟩
  exact (Category.assoc ..).trans he

theorem at_special (H : Moving j o b i m)
    {c : k →+* H.R} {v : Fin (n+1) → H.R} {l : Fin (n+1)} {h : v l = 1}
    (hv : H.v ≫ j = affinePoint c v l h) :
    b ≫ j = affinePoint ((Spec.preimage H.e).hom.comp c) ((Spec.preimage H.e).hom ∘ v) l
      (by simp [h]) := by
  refine (congrArg (· ≫ j) H.base.symm).trans ?_
  rw [Category.assoc,hv,affinePoint_natural_morphism]

theorem pencil_coordinates [Mono j] (H : Moving j o b i m) (hd : 0 < d)
    {a : Fin (n+1) → k} {l : Fin (n+1)} {h : a l = 1}
    (ha : o.val ≫ j = affinePoint (RingHom.id k) a l h) :
    ∃ (U : Moving j o b i m) (c : k →+* U.R) (v : Fin (n+1) → U.R)
      (l' : Fin (n+1)) (h' : v l' = 1) (B : Poly k),
        U.v ≫ j = affinePoint c v l' h' ∧ B.IsHomogeneous d ∧
        eval₂Hom (RingHom.id k) a B = 0 ∧ IsUnit (eval₂Hom c v B) := by
  obtain ⟨U,c,v,l',h',hv⟩ := H.local_coordinates
  obtain ⟨B,hB,hBa,hBv⟩ := separate_coordinates hd ha (U.at_special hv)
    (fun h => U.avoid (h ▸ U.through_base))
  have hr : eval₂Hom c v B ∉ (U.e (IsLocalRing.closedPoint K)).asIdeal := by
    have e : sp (Spec.preimage U.e).hom = U.e := Spec.map_preimage _
    have a' := closed_preimage (Spec.preimage U.e).hom (eval₂Hom c v B)
    rw [e,eval_comp] at a'
    exact mt a'.mp hBv
  obtain ⟨W,t,e,ht,he,_,hu⟩ := principal_neighbourhood U.e hr
  refine ⟨U.shrink W t e he,(Spec.preimage t).hom.comp c,(Spec.preimage t).hom ∘ v,
      l',by simp [h'],B,?_,hB,hBa,?_⟩
  · change (t ≫ U.v) ≫ j = _
    rw [Category.assoc,hv,affinePoint_natural_morphism]
  · rwa [eval_comp] at hu

/-- An equation of degree d over a smaller neighbourhood. It specializes
to the given equation and cuts out a family containing both sections. -/
theorem pencil [Mono j] (H : Moving j o b i m) (hj : j ≫ projectiveStructure k n = p)
    {F : Poly k} (hF : F.IsHomogeneous d) (hd : 0 < d)
    (ho : centre o ∈ locus j F) (hb : b (IsLocalRing.closedPoint K) ∈ locus j F) :
    ∃ (U : Moving j o b i m) (P : Poly U.R), P.IsHomogeneous d ∧
      MvPolynomial.map (Spec.preimage U.e).hom P =
        MvPolynomial.map (Spec.preimage (b ≫ p)).hom F ∧
      ∀ {Z : Scheme.{0}} {z : Z ⟶ U.Y} [IsClosedImmersion z], Cut z (U.f ≫ j) U.q P →
        Factors z U.s ∧ Factors z U.t := by
  obtain ⟨a,l,h,ha⟩ := fixed_coordinates j hj o
  obtain ⟨U,c,v,l',h',B,hv,hB,hBa,hu⟩ := H.pencil_coordinates hd ha
  have hFa := (field_vanishing ha hF hd).mp ho
  have hFv := (field_vanishing (U.at_special hv) hF hd).mp hb
  have hvp : U.v ≫ p = sp c := by
    rw [sp,← affinePoint_over c v l' h',← hv,Category.assoc,hj]
  let e := (Spec.preimage U.e).hom
  have he : e.comp c = (Spec.preimage (b ≫ p)).hom := by
    apply sp_inj
    have e₁ : sp e = U.e := Spec.map_preimage _
    have e₂ : sp (Spec.preimage (b ≫ p)).hom = b ≫ p := Spec.map_preimage _
    rw [← sp_comp,e₁,e₂,← hvp,← Category.assoc,U.base]
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  let r := eval₂Hom c v F * u
  let P := MvPolynomial.map c F - C r * MvPolynomial.map c B
  refine ⟨U,P,(hF.map c).sub (by simpa using (isHomogeneous_C _ r).mul (hB.map c)),?_,?_⟩
  · have hr : e r = 0 := by
      rw [show r = _ * u from rfl,map_mul,eval_comp]
      exact (congrArg (· * e u) hFv).trans (zero_mul _)
    change MvPolynomial.map e P = _
    rw [show P = _ - _ from rfl,map_sub,map_mul,map_C,hr,map_zero,
      zero_mul,sub_zero,MvPolynomial.map_map,he]
  · intro Z z _ hz
    constructor
    · have hsa : U.s ≫ U.f ≫ j = affinePoint c (c ∘ a) l (by simp [h]) := by
        rw [← Category.assoc,U.fixed,Category.assoc,Category.assoc,ha,← Category.assoc,hvp,
          sp,affinePoint_natural,RingHom.comp_id]
      apply (hz _ U.s (RingHom.id _) c _ _ _ (U.fixed_base.trans sp_id.symm) hsa).factors.mpr
      have vanish (A : Poly k) (hA : eval₂Hom (RingHom.id k) a A = 0) :
          eval₂Hom c (c ∘ a) A = 0 := by
        have h' := eval_comp (RingHom.id k) a c A
        rwa [RingHom.comp_id,hA,map_zero,eq_comm] at h'
      rw [show P = _ - _ from rfl,map_sub,map_mul,eval_map,eval_map,RingHom.id_comp,
        vanish F hFa,vanish B hBa,mul_zero,sub_zero]
    · have htv : U.t ≫ U.f ≫ j = affinePoint c v l' h' := by
        rw [← Category.assoc,U.moving,hv]
      apply (hz _ U.t (RingHom.id _) c _ _ _ (U.moving_base.trans sp_id.symm) htv).factors.mpr
      rw [show P = _ - _ from rfl,map_sub,map_mul,eval_map,eval_map,RingHom.id_comp,
        eval₂Hom_C,RingHom.id_apply,show r = _ * u from rfl,mul_assoc,mul_comm u,hu,
        mul_one,sub_self]

end Moving

end
end ConjectureE.Hypersurface
