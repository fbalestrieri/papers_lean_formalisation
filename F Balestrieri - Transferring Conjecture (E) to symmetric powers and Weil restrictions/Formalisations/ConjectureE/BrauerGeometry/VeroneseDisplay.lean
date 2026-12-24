import ConjectureE.BrauerGeometry.VeroneseVectors

/-! # Characterizing homogeneous polynomial morphisms on all local rings -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct

namespace ConjectureE.Gabber.Param.Veronese
open ProjectiveSpace Infinitesimal SheafLift SheafLift.RootTrace
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {m d n : ℕ} {X Y Z : Scheme.{0}}
    {R S T A : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A]

variable {F : Fin (d+1) → MvPolynomial (Fin (m+1)) R}
open MvPolynomial

/-- The projective point q is obtained from p by evaluating the forms
with coefficients pulled back along b. -/
def Displays (F : Fin (d+1) → MvPolynomial (Fin (m+1)) R)
    (b : X ⟶ space R) (p : X ⟶ P k m) (q : X ⟶ P k d) : Prop :=
  ∀ (T : Type) [CommRing T] [IsLocalRing T] (x : space T ⟶ X)
    (φ : R →+* T) (c : k →+* T) (v : Fin (m+1) → T),
    x ≫ b = spec φ → Shows c v (x ≫ p) → Shows c (values F φ v) (x ≫ q)

variable {b : X ⟶ space R} {p : X ⟶ P k m} {q t : X ⟶ P k d}

theorem Displays.pull (h : Displays F b p q) (u : Y ⟶ X) :
    Displays F (u ≫ b) (u ≫ p) (u ≫ q) := by
  intro T _ _ x φ c v e g
  rw [← Category.assoc] at e g ⊢
  exact h T (x ≫ u) φ c v e g

theorem Displays.unique (h : Displays F b p q) (g : Displays F b p t) :
    q = t := by
  apply local_ext
  intro T _ _ x
  obtain ⟨c,v,hv⟩ := normal_exists (x ≫ p)
  have he : x ≫ b = spec (Spec.preimage (x ≫ b)).hom := (Spec.map_preimage _).symm
  exact (h T x _ _ _ he hv.shows).unique (g T x _ _ _ he hv.shows)

theorem Displays.over (h : Displays F b p q) :
    q ≫ projectiveStructure k d = p ≫ projectiveStructure k m := by
  apply local_ext
  intro T _ _ x
  obtain ⟨c,v,hv⟩ := normal_exists (x ≫ p)
  have he : x ≫ b = spec (Spec.preimage (x ≫ b)).hom := (Spec.map_preimage _).symm
  rw [← Category.assoc,← Category.assoc,(h T x _ _ _ he hv.shows).over,hv.over]

theorem Family.affine (H : Family F n) (b : space S ⟶ space R)
    {p : space S ⟶ P k m} {c : k →+* S} {v : Fin (m+1) → S}
    (h : Normal c v p) : ∃ q, Displays F b p q := by
  let φ := (Spec.preimage b).hom
  have hb : spec φ = b := Spec.map_preimage _
  have g : Unimodular (values F φ v) := by
    obtain ⟨i,hi,-⟩ := h
    exact H.covers φ v hi
  obtain ⟨q,hq⟩ := g.point c
  refine ⟨q,?_⟩
  intro T _ _ x f r w hx hw
  let ψ := (Spec.preimage x).hom
  have ex : spec ψ = x := Spec.map_preimage _
  have ef : ψ.comp φ = f := spec_inj (by rw [← spec_comp,ex,hb,hx])
  have hg := h.shows.change ψ
  rw [ex] at hg
  have ec : ψ.comp c = r := spec_inj (hg.over.symm.trans hw.over)
  obtain ⟨u,hu⟩ := hg.scale hw
  have hq' := hq T ψ
  rw [values_comp,ex,ef,ec] at hq'
  apply hq'.scaled (u^n)
  exact H.scaled f u.val hu

theorem Family.realize (H : Family F n) (b : X ⟶ space R) (p : X ⟶ P k m) :
    ∃ q, Displays F b p q := by
  obtain ⟨C,hC⟩ := coordinate_cover p
  have E (i : C.I₀) : ∃ q, Displays F (C.f i ≫ b) (C.f i ≫ p) q := by
    obtain ⟨c,v,j,hj,he⟩ := hC i
    exact H.affine _ (c := c) (v := v) ⟨j,hj,he⟩
  choose q hq using E
  have eq (i j : C.I₀) : pullback.fst (C.f i) (C.f j) ≫ q i =
      pullback.snd (C.f i) (C.f j) ≫ q j := by
    apply ((hq i).pull _).unique
    rw [pullback.condition_assoc,pullback.condition_assoc]
    exact (hq j).pull _
  let Q := C.openCover.glueMorphisms q eq
  have e i : C.f i ≫ Q = q i := C.openCover.ι_glueMorphisms q eq i
  refine ⟨Q,?_⟩
  intro T _ _ x φ c v hx hv
  obtain ⟨i,u,hu⟩ := local_lift x C.openCover
  change u ≫ C.f i = x at hu
  rw [← hu,Category.assoc,e]
  apply hq i
  · rw [← Category.assoc,hu,hx]
  rw [← Category.assoc,hu]
  exact hv

end
end ConjectureE.Gabber.Param.Veronese
