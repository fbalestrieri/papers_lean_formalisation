import ConjectureE.EtaleFibre.TransitiveHilbert

/-! # Finite étale covers of a scheme and their affine presentations -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureE.EtaleScheme
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

/-- The category of finite étale schemes over U, allowing disconnected covers. -/
structure Cover (U : Scheme.{0}) where
  X : Scheme.{0}
  p : X ⟶ U
  [finite : IsFinite p]
  [etale : Etale p]

attribute [instance] Cover.finite Cover.etale

variable {U S : Scheme.{0}} {A B R E : Type} [CommRing A] [CommRing B]
    [CommRing R] [Field E]

instance : Category.{0} (Cover U) where
  Hom C D := {f : C.X ⟶ D.X // f ≫ D.p = C.p}
  id C := ⟨𝟙 C.X,Category.id_comp C.p⟩
  comp {C D F} f g := ⟨f.val ≫ g.val,by rw [Category.assoc,g.property,f.property]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

abbrev Points (C : Cover U) (q : S ⟶ U) := {x : S ⟶ C.X // x ≫ C.p = q}

def mapPoint {C D : Cover U} {q : S ⟶ U} (f : C ⟶ D) (x : Points C q) :
    Points D q :=
  ⟨x.val ≫ f.val,by rw [Category.assoc,f.property,x.property]⟩

/-- Recover an algebra map from a morphism between affine schemes over A. -/
theorem affine_map [Algebra A B] [Algebra A R] (f : Spec (.of R) ⟶ Spec (.of B))
    (hf : f ≫ spec (algebraMap A B) = spec (algebraMap A R)) :
    ∃ b : B →ₐ[A] R, spec b.toRingHom = f := by
  let g := Spec.preimage f
  have he : Spec.map g = f := Spec.map_preimage _
  have hw : CommRingCat.ofHom (algebraMap A B) ≫ g = CommRingCat.ofHom (algebraMap A R) := by
    apply Spec.map_injective
    rw [Spec.map_comp,he]
    exact hf
  exact ⟨⟨g.hom,fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hw) a⟩,he⟩

theorem affine_over [Algebra A B] [Algebra A R] (f : B →ₐ[A] R) :
    spec f.toRingHom ≫ spec (algebraMap A B) = spec (algebraMap A R) := by
  rw [spec_comp]
  exact congrArg spec f.comp_algebraMap

namespace Cover

variable (C : Cover U) (j : Spec (.of A) ⟶ U)

def model : EtaleFibre.Cover A := by
  let M := Disc.FiniteChart.ofFinite C.p j
  letI := (EtaleLine.chart_etale M).1
  exact ⟨M.ring⟩

def inc : Spec (.of (C.model j).B) ⟶ C.X := (Disc.FiniteChart.ofFinite C.p j).lift

theorem cartesian : IsPullback (C.inc j) (spec (algebraMap A (C.model j).B)) C.p j :=
  (Disc.FiniteChart.ofFinite C.p j).sq

variable [Algebra A E] {q : Spec (.of E) ⟶ U}

def toGlobal (h : spec (algebraMap A E) ≫ j = q) (x : EtaleFibre.Points (C.model j) E) :
    Points C q :=
  ⟨spec x.toRingHom ≫ C.inc j, by
    rw [Category.assoc,(C.cartesian j).w,← Category.assoc,affine_over,h]⟩

theorem toGlobal_bijective (h : spec (algebraMap A E) ≫ j = q) :
    Function.Bijective (C.toGlobal j h) := by
  constructor
  · intro x y he
    have H := (C.cartesian j).hom_ext (k := spec x.toRingHom) (l := spec y.toRingHom)
      (congrArg Subtype.val he) ((affine_over x).trans (affine_over y).symm)
    exact AlgHom.ext fun b => DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Spec.map_injective H)) b
  · intro x
    let sq := C.cartesian j
    let f := sq.lift x.val (spec (algebraMap A E)) (x.property.trans h.symm)
    obtain ⟨b,hb⟩ := affine_map f (sq.lift_snd _ _ _)
    exact ⟨b,Subtype.ext (show spec b.toRingHom ≫ C.inc j = x.val by rw [hb]; exact sq.lift_fst _ _ _)⟩

def pointEquiv (h : spec (algebraMap A E) ≫ j = q) :
    EtaleFibre.Points (C.model j) E ≃ Points C q :=
  Equiv.ofBijective _ (C.toGlobal_bijective j h)

end Cover

instance finite_points (C : Cover U) (q : Spec (.of E) ⟶ U) : Finite (Points C q) :=
  Finite.of_equiv _ (C.pointEquiv q (q := q)
    (show spec (algebraMap E E) ≫ q = q by
      change Spec.map (𝟙 (CommRingCat.of E)) ≫ q = q
      rw [Spec.map_id,Category.id_comp]))

/-- Naturality of the point equivalence with respect to arrows over U. -/
theorem affine_arrow (j : Spec (.of A) ⟶ U) {C D : Cover U} (f : C ⟶ D) :
    ∃ b : (D.model j).B →ₐ[A] (C.model j).B,
      ∀ (L : Type) [Field L] [Algebra A L] (q : Spec (.of L) ⟶ U)
        (h : spec (algebraMap A L) ≫ j = q) (x : EtaleFibre.Points (C.model j) L),
        D.pointEquiv j h (x.comp b) = mapPoint f (C.pointEquiv j h x) := by
  let g := spec (algebraMap A (C.model j).B)
  have he : (C.inc j ≫ f.val) ≫ D.p = g ≫ j := by
    rw [Category.assoc,f.property]
    exact (C.cartesian j).w
  let u := (D.cartesian j).lift _ _ he
  obtain ⟨b,hb⟩ := affine_map u ((D.cartesian j).lift_snd _ _ _)
  have hi : spec b.toRingHom ≫ D.inc j = C.inc j ≫ f.val := by
    rw [hb]
    exact (D.cartesian j).lift_fst _ _ _
  refine ⟨b,fun L _ _ q h x => Subtype.ext ?_⟩
  change spec (x.toRingHom.comp b.toRingHom) ≫ D.inc j =
    (spec x.toRingHom ≫ C.inc j) ≫ f.val
  rw [← spec_comp,Category.assoc,hi,Category.assoc]

/-- The pullback of an integral finite étale cover to a nonempty open
affine is integral when the base is connected. -/
theorem domain_model (C : Cover U) [IsIntegral C.X] [PreconnectedSpace U]
    (j : Spec (.of A) ⟶ U) [IsOpenImmersion j] [Nontrivial A] :
    IsDomain (C.model j).B := by
  have hc : IsClopen (Set.range C.p) :=
    ⟨C.p.isClosedMap.isClosed_range,C.p.isOpenMap.isOpen_range⟩
  haveI : Surjective C.p := ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty _))⟩
  let g := spec (algebraMap A (C.model j).B)
  haveI : Surjective g := MorphismProperty.of_isPullback (C.cartesian j) inferInstance
  haveI : IsOpenImmersion (C.inc j) :=
    MorphismProperty.of_isPullback (C.cartesian j).flip inferInstance
  have ne : Nonempty (Spec (.of (C.model j).B)) :=
    Nonempty.map (Function.surjInv g.surjective) (inferInstance : Nonempty (PrimeSpectrum A))
  exact (affine_isIntegral_iff _).mp (@isIntegral_of_isOpenImmersion _ _ (C.inc j) _ _ ne)

end
end ConjectureE.EtaleScheme
