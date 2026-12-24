import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Gluing regular functions specified on affine tests

Local values are required only on a class of affine tests closed
under precomposition. Such tests need to cover the source. On a
proper integral scheme a value zero at one point implies that all the
prescribed values vanish.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Polynomial
namespace ConjectureE.Regular
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S]

def value (a : R) : Spec (.of R) ⟶ Spec (.of ℤ[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom R) a))

theorem map_value (f : R →+* S) (a : R) :
    Spec.map (CommRingCat.ofHom f) ≫ value a = value (f a) := by
  rw [value,value,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  rw [CommRingCat.hom_comp,CommRingCat.hom_ofHom,CommRingCat.hom_ofHom,CommRingCat.hom_ofHom]
  exact Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp)

theorem comp_value (f : Spec (.of S) ⟶ Spec (.of R)) (a : R) :
    f ≫ value a = value ((Spec.preimage f).hom a) := by
  rw [← map_value]
  exact congrArg (· ≫ value a) (Spec.map_preimage f).symm

def eval (x : Spec (.of R) ⟶ X) : Γ(X,⊤) →+* R :=
  (x.appTop ≫ (Scheme.ΓSpecIso _).hom).hom

def sectionOf (f : X ⟶ Spec (.of ℤ[X])) : Γ(X,⊤) :=
  ((Scheme.ΓSpecIso _).inv ≫ f.appTop).hom Polynomial.X

theorem eval_comp (f : X ⟶ Spec (.of ℤ[X])) (x : Spec (.of R) ⟶ X)
    (a : R) (h : x ≫ f = value a) : eval x (sectionOf f) = a := by
  have he : (Scheme.ΓSpecIso _).inv ≫ f.appTop ≫ x.appTop ≫
      (Scheme.ΓSpecIso _).hom = CommRingCat.ofHom (Polynomial.eval₂RingHom
        (Int.castRingHom R) a) := by
    rw [← Category.assoc f.appTop,← Scheme.Hom.comp_appTop,h,value,
      Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc]
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) Polynomial.X).trans (by simp)

structure Values (X : Scheme.{0}) where
  has : ∀ {A : Type} [CommRing A], (Spec (.of A) ⟶ X) → A → Prop
  uniq : ∀ {A : Type} [CommRing A] {x : Spec (.of A) ⟶ X} {a b : A},
    has x a → has x b → a = b
  restrict : ∀ {A B : Type} [CommRing A] [CommRing B]
    {x : Spec (.of A) ⟶ X} {a : A}, has x a → ∀ f : A →+* B,
      has (Spec.map (CommRingCat.ofHom f) ≫ x) (f a)
  covers : ∀ t : X, ∃ (A : CommRingCat.{0}) (x : Spec A ⟶ X) (a : A),
    IsOpenImmersion x ∧ t ∈ Set.range x ∧ has x a

namespace Values
variable (V : Values X)

theorem natural {x : Spec (.of R) ⟶ X} {a : R} (ha : V.has x a)
    (r : Spec (.of S) ⟶ Spec (.of R)) : V.has (r ≫ x) ((Spec.preimage r).hom a) := by
  have h := V.restrict ha (Spec.preimage r).hom
  rwa [show CommRingCat.ofHom (Spec.preimage r).hom = Spec.preimage r from rfl,
    Spec.map_preimage] at h

theorem agree {x : Spec (.of R) ⟶ X} {a : R} (ha : V.has x a)
    {y : Spec (.of S) ⟶ X} {b : S} (hb : V.has y b)
    (f : Y ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of S)) (e : f ≫ x = g ≫ y) :
    f ≫ value a = g ≫ value b := by
  apply Y.affineCover.hom_ext
  intro i
  let t := Y.affineCover.f i
  have h := V.natural ha (t ≫ f)
  rw [Category.assoc,e,← Category.assoc] at h
  have eq := V.uniq h (V.natural hb (t ≫ g))
  rw [← Category.assoc,← Category.assoc,comp_value,comp_value]
  exact congrArg value eq

theorem glue : ∃ w : Γ(X,⊤), ∀ (A : Type) [CommRing A]
    (x : Spec (.of A) ⟶ X) (a : A), V.has x a → eval x w = a := by
  choose B u b op mem has using V.covers
  let C : Scheme.AffineOpenCover.{0} X := ⟨X,B,u,id,mem,op⟩
  let v (i : C.I₀) := value (b i)
  have he (i j : C.I₀) : pullback.fst (C.f i) (C.f j) ≫ v i =
      pullback.snd (C.f i) (C.f j) ≫ v j :=
    V.agree (has i) (has j) _ _ pullback.condition
  let f := C.openCover.glueMorphisms v he
  have hf (i : C.I₀) : C.f i ≫ f = v i := C.openCover.ι_glueMorphisms v he i
  refine ⟨sectionOf f, ?_⟩
  intro A _ x a ha
  apply eval_comp
  apply Scheme.Cover.hom_ext (C.openCover.pullback₁ x)
  intro i
  let l := pullback.fst x (C.f i)
  let r := pullback.snd x (C.f i)
  change l ≫ x ≫ f = l ≫ value a
  rw [← Category.assoc,show l ≫ x = r ≫ C.f i from pullback.condition,Category.assoc,hf]
  exact V.agree (has i) ha r l pullback.condition.symm

end Values

end
end ConjectureE.Regular
