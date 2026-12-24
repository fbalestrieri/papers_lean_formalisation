import ConjectureE.EtaleLine.EtaleTaylor
import ConjectureE.Disc.FiniteChart

/-! # The common chart for the two affine coordinates of a projective line -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace ConjectureE.EtaleLine
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R A B S W : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing S] [CommRing W]

/-- Change from the standard coordinate to its reciprocal. -/
theorem localization_swap [Algebra R[X] S] [Algebra R S] [IsScalarTower R R[X] S]
    [IsLocalization.Away (X : R[X]) S] (g : R[X] →ₐ[R] S)
    (inv : algebraMap R[X] S X * g X = 1) :
    @IsLocalization.Away _ _ X S _ g.toRingHom.toAlgebra := by
  have hu : IsUnit (g X) := isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans inv⟩
  let u := IsLocalization.Away.lift (S := S) (X : R[X]) (g := g.toRingHom) hu
  have he (p : R[X]) : u (algebraMap R[X] S p) = g p :=
    IsLocalization.Away.lift_eq _ _ _
  have hx : u (g X) = algebraMap R[X] S X := by
    have e := congrArg u inv
    rw [map_mul,he,map_one] at e
    exact hu.mul_left_cancel (e.trans ((mul_comm _ _).trans inv).symm)
  have hc (r : R) : u (algebraMap R S r) = algebraMap R S r := by
    rw [IsScalarTower.algebraMap_apply R R[X] S,he]
    exact (g.commutes r).trans (IsScalarTower.algebraMap_apply R R[X] S r)
  have eg : u.comp g.toRingHom = algebraMap R[X] S := by
    apply Polynomial.ringHom_ext
    · intro r
      change u (g (algebraMap R R[X] r)) = _
      rw [g.commutes,hc,IsScalarTower.algebraMap_apply R R[X] S]
      rfl
    · exact hx
  have hi : u.comp u = RingHom.id S := by
    apply IsLocalization.ringHom_ext (.powers (X : R[X]))
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply,RingHom.comp_apply,he]
    exact DFunLike.congr_fun eg p
  refine @IsLocalization.Away.mk _ _ _ _ g.toRingHom.toAlgebra _ hu ?_ ?_
  · intro s
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (X : R[X]) (u s)
    have h := congrArg u ha
    rw [map_mul,map_pow,he,he,show u (u s) = s from DFunLike.congr_fun hi s] at h
    exact ⟨n,a,h⟩
  · intro a b hab
    have h : algebraMap R[X] S a = algebraMap R[X] S b := by
      rw [← eg]
      exact congrArg u hab
    exact IsLocalization.Away.exists_of_eq _ h

abbrev Torus (R : Type) [CommRing R] := Localization.Away (X : R[X])

def direct (R : Type) [CommRing R] : R[X] →ₐ[R] Torus R :=
  IsScalarTower.toAlgHom _ _ _

def reciprocal (R : Type) [CommRing R] : R[X] →ₐ[R] Torus R :=
  aeval (IsLocalization.Away.invSelf (X : R[X]))

theorem direct_inv : direct R X * reciprocal R X = 1 := by
  rw [reciprocal,aeval_X]
  exact IsLocalization.Away.mul_invSelf _

theorem reciprocal_loc :
    @IsLocalization.Away _ _ X (Torus R) _ (reciprocal R).toRingHom.toAlgebra :=
  localization_swap _ direct_inv

theorem pushout_of_spec {P Q T U : CommRingCat.{0}} {a : P ⟶ Q} {b : P ⟶ T}
    {f : Q ⟶ U} {g : T ⟶ U}
    (h : IsPullback (Spec.map f) (Spec.map g) (Spec.map a) (Spec.map b)) :
    IsPushout a b f g := by
  have he : IsPullback f.op g.op a.op b.op := IsPullback.of_map_of_faithful Scheme.Spec h
  exact he.unop.flip

/-- Pullbacks of a principal localization in the category of schemes
induce the corresponding localization on the coordinate rings. -/
theorem localization_square [Algebra A B] [Algebra S W] (x : A) (u : A →+* S)
    (hu : @IsLocalization.Away _ _ x S _ u.toAlgebra) (v : B →+* W)
    (h : IsPullback (Spec.map (CommRingCat.ofHom v)) (Disc.base S W) (Disc.base A B)
      (Spec.map (CommRingCat.ofHom u))) :
    @IsLocalization.Away _ _ (algebraMap A B x) W _ v.toAlgebra := by
  letI := u.toAlgebra
  letI := v.toAlgebra
  letI := ((algebraMap S W).comp u).toAlgebra
  haveI : IsScalarTower A S W := .of_algebraMap_eq' rfl
  haveI : IsScalarTower A B W :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (pushout_of_spec h).w.symm)
  have he : Algebra.IsPushout A B S W :=
    CommRingCat.isPushout_iff_isPushout.mp (pushout_of_spec h)
  have hl := (Algebra.isLocalization_iff_isPushout (.powers x) S).mpr he
  rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at hl
  exact hl

variable {T Y : Scheme.{0}} {p : T ⟶ Y} {a : Spec (.of R[X]) ⟶ Y}

theorem chart_etale [Etale p] {v : Spec (.of A) ⟶ Y} (B : Disc.FiniteChart p v) :
    Algebra.Etale A B.ring ∧ Module.Flat A B.ring := by
  haveI : Etale (Disc.base A B.ring) := MorphismProperty.of_isPullback B.sq inferInstance
  rw [← RingHom.etale_algebraMap, ← RingHom.flat_algebraMap_iff]
  exact ⟨HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom
    (algebraMap A B.ring)) |>.mp inferInstance,
    Flat.SpecMap_iff (f := CommRingCat.ofHom (algebraMap A B.ring)) |>.mp inferInstance⟩

theorem chart_restrict (B : Disc.FiniteChart p a) [Algebra R B.ring]
    [IsScalarTower R R[X] B.ring] [Algebra R S] (u : R[X] →ₐ[R] S)
    (hu : @IsLocalization.Away _ _ X S _ u.toRingHom.toAlgebra)
    {v : Spec (.of S) ⟶ Y} (h : Spec.map (CommRingCat.ofHom u.toRingHom) ≫ a = v)
    (D : Disc.FiniteChart p v) [Algebra R D.ring] [IsScalarTower R S D.ring] :
    ∃ f : B.ring →ₐ[R] D.ring, f (coord R B.ring) = algebraMap S D.ring (u X) ∧
      @IsLocalization.Away _ _ (coord R B.ring) D.ring _ f.toRingHom.toAlgebra := by
  subst v
  obtain ⟨l,hl⟩ : ∃ l : B.ring ⟶ D.ring, IsPullback (Spec.map l) (Disc.base S D.ring)
      (Disc.base R[X] B.ring) (Spec.map (CommRingCat.ofHom u.toRingHom)) := by
    have aux (l : Spec D.ring ⟶ Spec B.ring)
        (e : IsPullback l (Disc.base S D.ring) (Disc.base R[X] B.ring)
          (Spec.map (CommRingCat.ofHom u.toRingHom))) :
        IsPullback (Spec.map (Spec.preimage l)) (Disc.base S D.ring) (Disc.base R[X] B.ring)
          (Spec.map (CommRingCat.ofHom u.toRingHom)) := by rwa [Spec.map_preimage]
    exact ⟨_,aux _ (D.sq.of_right' B.sq)⟩
  have e : l.hom.comp (algebraMap R[X] B.ring) = (algebraMap S D.ring).comp u.toRingHom :=
    congrArg CommRingCat.Hom.hom (pushout_of_spec hl).w
  let f : B.ring →ₐ[R] D.ring :=
    { l.hom with
      commutes' := fun r => by
        change l.hom (algebraMap R B.ring r) = _
        rw [IsScalarTower.algebraMap_apply R R[X] B.ring, ← RingHom.comp_apply,e,
          RingHom.comp_apply, IsScalarTower.algebraMap_apply R S D.ring]
        exact congrArg (algebraMap S D.ring) (u.commutes r) }
  exact ⟨f,DFunLike.congr_fun e X,localization_square X u.toRingHom hu l.hom hl⟩

end
end ConjectureE.EtaleLine
