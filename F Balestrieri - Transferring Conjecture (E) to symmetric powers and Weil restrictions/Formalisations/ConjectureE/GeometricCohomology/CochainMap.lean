import ConjectureE.GeometricCohomology.SingularCohomology

/-! # Maps of cochains and change of coefficients -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Cohomology

open CategoryTheory AlgebraicTopology

variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}

def cochainMap (f : C ⟶ D) (φ : K →+* L) (n : ℕ) :
    Cochain D K n →ₛₗ[φ] Cochain C L n where
  toFun x := φ.toIntAlgHom.toLinearMap.comp (x.comp (f.f n).hom)
  map_add' x y := by
    ext z
    exact map_add φ _ _
  map_smul' c x := by
    ext z
    exact map_mul φ _ _

theorem cochainMap_apply (f : C ⟶ D) (φ : K →+* L) (x : Cochain D K n) (y : C.X n) :
    cochainMap f φ n x y = φ (x ((f.f n).hom y)) := rfl

theorem d_map (f : C ⟶ D) (φ : K →+* L) (x : Cochain D K a) (b : ℕ) :
    d C L a b (cochainMap f φ a x) = cochainMap f φ b (d D K a b x) := by
  ext y
  rw [d_apply,cochainMap_apply,cochainMap_apply,d_apply,
    ← LinearMap.comp_apply (f.f a).hom,← ModuleCat.hom_comp,← f.comm,ModuleCat.hom_comp]
  rfl

def cycleMap (f : C ⟶ D) (φ : K →+* L) (n : ℕ) :
    cocycles D K n →ₛₗ[φ] cocycles C L n :=
  ((cochainMap f φ n).domRestrict _).codRestrict _ (fun x => by
    change d C L n (n+1) (cochainMap f φ n x.val) = 0
    rw [d_map,show d D K n (n+1) x.val = 0 from x.property,map_zero])

def induced (f : C ⟶ D) (φ : K →+* L) (n : ℕ) : H D K n →ₛₗ[φ] H C L n :=
  (boundaries D K n).mapQ (boundaries C L n) (cycleMap f φ n) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨cochainMap f φ (n-1) x,Subtype.ext (d_map f φ x n)⟩)

abbrev pull (f : C ⟶ D) (K : Type) [CommRing K] (n : ℕ) : H D K n →ₗ[K] H C K n :=
  induced f (RingHom.id _) n

abbrev change (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (φ : K →+* L) (n : ℕ) :=
  induced (𝟙 C) φ n

end Node.Cohomology

end
end ConjectureE.GeometricCohomology
