import ConjectureE.Hensel.HenselDiagram
import ConjectureE.Ultra.UltraDiagram

/-! # Affine coordinates of points over ultraproducts -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {ι k R S : Type} [Field k] [CommRing R] [CommRing S]
    {X Y Z : Scheme.{0}} [IsAffine X] [IsAffine Y] [IsAffine Z]

def coordHom (p : space R ⟶ X) : Γ(X,⊤) →+* R :=
  (Spec.preimage (p ≫ X.isoSpec.hom)).hom

def coeff (p : X ⟶ space k) : k →+* Γ(X,⊤) :=
  (Spec.preimage (X.isoSpec.inv ≫ p)).hom

def point (X : Scheme.{0}) [IsAffine X] (q : Γ(X,⊤) →+* R) : space R ⟶ X :=
  spec q ≫ X.isoSpec.inv

theorem point_coord (x : space R ⟶ X) : point X (coordHom x) = x := by
  change Spec.map (Spec.preimage _) ≫ _ = _
  rw [Spec.map_preimage,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem coord_point (q : Γ(X,⊤) →+* R) : coordHom (point X q) = q := by
  unfold coordHom point
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id, spec,Spec.preimage_map]
  rfl

theorem coord_injective : Function.Injective (coordHom (X := X) (R := R)) :=
  Function.LeftInverse.injective (point_coord (X := X) (R := R))

theorem coord_comp (x : space R ⟶ X) (f : X ⟶ Y) :
    coordHom (x ≫ f) = (coordHom x).comp f.appTop.hom := by
  unfold coordHom
  rw [Category.assoc,← Scheme.isoSpec_hom_naturality,← Category.assoc,
      Spec.preimage_comp,Spec.preimage_map]
  rfl

theorem coord_spec (x : space R ⟶ X) (u : R →+* S) :
    coordHom (spec u ≫ x) = u.comp (coordHom x) := by
  unfold coordHom
  rw [Category.assoc,Spec.preimage_comp,spec,Spec.preimage_map]
  rfl

theorem spec_coeff (p : X ⟶ space k) : spec (coeff p) = X.isoSpec.inv ≫ p :=
  Spec.map_preimage _

theorem coeff_comp (f : X ⟶ Y) (p : Y ⟶ space k) :
    f.appTop.hom.comp (coeff p) = coeff (f ≫ p) := by
  have e : spec (f.appTop.hom.comp (coeff p)) = spec (coeff (f ≫ p)) := by
    rw [← spec_comp,spec_coeff,spec_coeff,← Category.assoc]
    exact congrArg (· ≫ p) (Scheme.isoSpec_inv_naturality f)
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

theorem coeff_finite (p : X ⟶ space k) [LocallyOfFiniteType p] :
    (coeff p).FiniteType := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom (coeff p))).mp
  change LocallyOfFiniteType (spec (coeff p))
  rw [spec_coeff]
  infer_instance

theorem coord_coeff (p : X ⟶ space k) (x : space R ⟶ X) (c : k →+* R) :
    (coordHom x).comp (coeff p) = c ↔ x ≫ p = spec c := by
  have he : spec ((coordHom x).comp (coeff p)) = x ≫ p := by
    rw [← spec_comp,spec_coeff,← Category.assoc]
    exact congrArg (· ≫ p) (point_coord x)
  rw [← he]
  exact ⟨fun h => congrArg spec h,fun h => congrArg CommRingCat.Hom.hom (Spec.map_injective h)⟩

variable (U : Ultrafilter ι) {L : ι → Type} [∀ i, CommRing (L i)]

def limitPoint (p : ∀ i, space (L i) ⟶ X) : space (Product U L) ⟶ X :=
  point X (assemble U fun i => coordHom (p i))

theorem limit_over (p : ∀ i, space (L i) ⟶ X) (a : X ⟶ space k)
    (c : ∀ i, k →+* L i) (h : ∀ i, p i ≫ a = spec (c i)) :
    limitPoint U p ≫ a = spec (assemble U c) := by
  rw [← coord_coeff,limitPoint,coord_point]
  exact RingHom.ext fun z => congrArg (mk U L) (funext fun i =>
    DFunLike.congr_fun ((coord_coeff a (p i) (c i)).mpr (h i)) z)

theorem limit_comp {M : ι → Type} [∀ i, CommRing (M i)]
    (p : ∀ i, space (L i) ⟶ X) (u : ∀ i, L i →+* M i) :
    spec (map U u) ≫ limitPoint U p = limitPoint U (fun i => spec (u i) ≫ p i) := by
  apply coord_injective
  rw [coord_spec,limitPoint,limitPoint,coord_point,coord_point,map_assemble]
  simp_rw [coord_spec]

/-- Transfer compatible points between three affine schemes of finite
type, including the equation involving the varying automorphism. -/
theorem affine_pair (a : X ⟶ space k) (b : Y ⟶ space k) (c : Z ⟶ space k)
    [LocallyOfFiniteType a] [LocallyOfFiniteType b] [LocallyOfFiniteType c]
    (d : X ⟶ Y) (l r : X ⟶ Z) (hd : d ≫ b = a) (hl : l ≫ c = a) (hr : r ≫ c = a)
    (j : ∀ i, k →+* L i) (x : ∀ i, space (L i) ⟶ Y) (σ : ∀ i, L i →+* L i)
    (hx : ∀ i, x i ≫ b = spec (j i)) (hσ : ∀ i, (σ i).comp (j i) = j i)
    (z : space (Product U L) ⟶ X) (hz : z ≫ d = limitPoint U x)
    (ez : z ≫ r = spec (map U σ) ≫ z ≫ l) :
    ∀ᶠ i in U, ∃ t : space (L i) ⟶ X, t ≫ d = x i ∧
      t ≫ r = spec (σ i) ≫ t ≫ l := by
  have e := descend_pair U (coeff a) (coeff b) (coeff c)
    (coeff_finite a) (coeff_finite b) (coeff_finite c)
    d.appTop.hom l.appTop.hom r.appTop.hom
    (by rw [coeff_comp,hd]) (by rw [coeff_comp,hl]) (by rw [coeff_comp,hr])
    j (fun i => coordHom (x i)) σ (fun i => (coord_coeff b _ _).mpr (hx i)) hσ
    (coordHom z) (by rw [← coord_comp,hz,limitPoint,coord_point])
    (by rw [← coord_comp,← coord_comp,ez,coord_spec])
  filter_upwards [e] with i hi
  obtain ⟨t,ht,et⟩ := hi
  refine ⟨point X t,coord_injective ?_,coord_injective ?_⟩
  · rw [coord_comp,coord_point,ht]
  rw [coord_comp,coord_spec,coord_comp,coord_point,et]

end
end ConjectureE.Ultra
