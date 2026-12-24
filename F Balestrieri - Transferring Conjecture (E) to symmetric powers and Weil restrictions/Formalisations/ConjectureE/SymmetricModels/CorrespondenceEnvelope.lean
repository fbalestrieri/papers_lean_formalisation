import ConjectureE.SymmetricModels.CorrespondenceNishimura

/-! # Lifting integral curves and zero-cycle relations through a proper modification -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureE.GeometricModels
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.AuxiliaryIncidence
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.CorrespondenceCycles
open Infinitesimal SheafLift NumberField
open ZeroCycle
open ConjectureEGeometry ChowFiniteOrder PrincipalOrders PrincipalDegree
namespace Modification
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open CurveMap

/-- A proper envelope lifts field-valued points without extending their residue fields. -/
def Envelope (f : Y ⟶ X) : Prop :=
  ∀ (F : Type) [Field F] (x : space F ⟶ X), ∃ y : space F ⟶ Y, y ≫ f = x

variable {f : Y ⟶ X}

theorem Envelope.change (H : Envelope f) {i : V ⟶ X} {g : U ⟶ V} {j : U ⟶ Y}
    (sq : IsPullback j g f i) : Envelope g := by
  intro F hF x
  obtain ⟨z,hz⟩ := H F (x ≫ i)
  exact ⟨sq.lift _ _ hz,sq.lift_snd _ _ hz⟩

theorem Envelope.cycles [IsProper f] [JacobsonSpace X] [JacobsonSpace Y]
    (H : Envelope f) (p : X ⟶ space k) [LocallyOfFiniteType p] :
    Function.Surjective (push f) := by
  have lift (x : ClosedPoint X) : ∃ z, push f z = point x := by
    let a := X.fromSpecResidueField x.val
    haveI : IsClosedImmersion a := isClosed_singleton_iff_isClosedImmersion.mp x.property
    obtain ⟨b,hb⟩ := H (X.residueField x.val) a
    haveI : IsClosedImmersion (b ≫ f) := by rw [hb]; infer_instance
    haveI := IsClosedImmersion.of_comp b f
    refine ⟨ofFieldPoint b,?_⟩
    rw [push_ofFieldPoint,ofFieldPoint,push_congr hb]
    exact of_residue_point p x
  choose v hv using lift
  let t : ZeroCycle X →+ ZeroCycle Y := FreeAbelianGroup.lift v
  have e : (push f).comp t = AddMonoidHom.id _ := by
    apply FreeAbelianGroup.lift_ext
    intro x
    exact (congrArg (push f) (FreeAbelianGroup.lift_apply_of v x)).trans (hv x)
  exact fun z => ⟨t z,DFunLike.congr_fun e z⟩

theorem Envelope.chow [IsProper f] (H : Envelope f)
    (q : Y ⟶ space k) [IsProper q] (p : X ⟶ space k) [IsProper p] (e : f ≫ p = q) :
    Function.Surjective (CH0.push q p f e) := by
  haveI := LocallyOfFiniteType.jacobsonSpace p
  haveI := LocallyOfFiniteType.jacobsonSpace q
  intro t
  obtain ⟨z,rfl⟩ := CH0.mk_surjective p t
  obtain ⟨u,rfl⟩ := H.cycles p z
  exact ⟨CH0.mk q u,CH0.push_mk ..⟩

variable [CharZero k]

/-- Completing a generic lift of an integral curve gives a finite birational
modification mapping to the envelope. -/
theorem curve_lift (C : Curve) (p : C.scheme ⟶ space k) [IsProper p]
    (g : T ⟶ C.scheme) [IsProper g] (H : Envelope g) :
    ∃ (N : Curve) (W : Scheme.{0}) (j : W ⟶ N.scheme) (l : N.scheme ⟶ T),
      AlgebraicGeometry.IsIntegral W ∧ IsOpenImmersion j ∧ IsFinite l ∧
      IsFinite (l ≫ g) ∧ Surjective (l ≫ g) ∧ IsOpenImmersion (j ≫ l ≫ g) := by
  obtain ⟨a,ha⟩ := H C.scheme.functionField (genericMorphism C.scheme)
  have he : a ≫ g = C.scheme.fromSpecStalk (genericPoint C.scheme) ≫ 𝟙 _ := by
    rw [Category.comp_id]; exact ha
  let r := Scheme.PartialMap.ofFromSpecStalk (𝟙 _) g a he
  have hr : r.hom ≫ g = r.domain.ι :=
    (Scheme.PartialMap.ofFromSpecStalk_comp (𝟙 _) g a he).trans (Category.comp_id _)
  haveI : Nonempty r.domain.toScheme := r.dense_domain.nonempty.to_subtype
  haveI := isIntegral_of_isOpenImmersion r.domain.ι
  haveI : AlgebraicGeometry.IsNoetherian r.domain.toScheme :=
    { toIsLocallyNoetherian := isLocallyNoetherian_of_isOpenImmersion r.domain.ι
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace r.domain.ι }
  let W : Curve := ⟨r.domain.toScheme,(dim_open r.domain.ι p).trans C.dimension⟩
  haveI : IsOpenImmersion (r.hom ≫ g) := by rw [hr]; infer_instance
  haveI := locallyOfFiniteType_of_comp r.hom g
  haveI := IsSeparated.of_comp r.hom g
  have hn : ¬ (Set.range r.hom).Subsingleton := by
    intro h
    apply curve_nonconstant W (r.hom ≫ g)
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact congrArg g (h (Set.mem_range_self u) (Set.mem_range_self v))
  obtain ⟨N,j,l,_,_,e⟩ := CurveMap.complete W r.hom (g ≫ p) hn
  haveI : IsOpenImmersion (j ≫ l ≫ g) := by rw [← Category.assoc,e]; infer_instance
  haveI := open_dominant (j ≫ l ≫ g)
  haveI := IsDominant.of_comp j (l ≫ g)
  haveI := surjective_of_isDominant_of_isClosed_range (l ≫ g) (l ≫ g).isClosedMap.isClosed_range
  haveI := ChowCurveImage.isFinite_of_nonconstant N (l ≫ g)
    (nonconstant_of_surjective C (l ≫ g))
  exact ⟨N,_,j,l,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

theorem Envelope.relations_le [IsProper f] [JacobsonSpace X] (H : Envelope f)
    (q : Y ⟶ space k) [IsProper q] (p : X ⟶ space k) [IsProper p] :
    relations p ≤ (relations q).map (push f) := by
  rw [relations_eq_rationalEquivalence]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨E,z,rfl⟩
  let i := E.inclusion
  let a := pullback.fst f i
  let g := pullback.snd f i
  haveI := LocallyOfFiniteType.jacobsonSpace q
  haveI := LocallyOfFiniteType.jacobsonSpace (i ≫ p)
  obtain ⟨N,W,j,l,_,_,_,_,_,_⟩ := curve_lift E.curve (i ≫ p) g
    (H.change (IsPullback.of_hasPullback f i))
  let v := l ≫ a
  let u := l ≫ g
  let t := Chow.principalDivisor N (Units.map (CurveMap.pull u) z)
  refine ⟨push v t,?_,?_⟩
  · apply (QuotientAddGroup.eq_zero_iff _).mp
    change CH0.mk q (push v t) = 0
    rw [← CH0.push_mk (v ≫ q) q v rfl,principal_family,map_zero]
  · have eq : v ≫ f = u ≫ i := by
      unfold v u a g
      rw [Category.assoc,Category.assoc,pullback.condition]
    change push f (push v t) = push i (Chow.principalDivisor E.curve z)
    rw [← push_comp,push_congr eq,push_comp,push_eq_pushforward u]
    exact congrArg (push i) (birational_principal (i ≫ p) j u z)

/-- To descend a homomorphism on Chow groups along a proper envelope it
suffices to check equality over equal pushed *cycles*. -/
theorem Envelope.descend [IsProper f] [JacobsonSpace X] (H : Envelope f)
    (q : Y ⟶ space k) [IsProper q] (p : X ⟶ space k) [IsProper p] (e : f ≫ p = q)
    {G : Type} [AddCommGroup G] (u : CH0 q →+ G)
    (hu : ∀ z, push f z = 0 → u (CH0.mk q z) = 0) :
    ∃ g : CH0 p →+ G, ∀ z, g (CH0.push q p f e z) = u z := by
  have hk : (CH0.push q p f e).ker ≤ u.ker := by
    intro x hx
    obtain ⟨z,rfl⟩ := CH0.mk_surjective q x
    rw [AddMonoidHom.mem_ker,CH0.push_mk] at hx
    obtain ⟨w,hw,he⟩ := H.relations_le q p ((QuotientAddGroup.eq_zero_iff _).mp hx)
    have h := hu (z - w) (by rw [map_sub,he,sub_self])
    have hn : CH0.mk q w = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hw
    rwa [map_sub,hn,sub_zero] at h
  exact ⟨AddMonoidHom.liftOfSurjective (CH0.push q p f e) (H.chow q p e) ⟨u,hk⟩,
    fun z => AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z⟩

end
end Modification
end ConjectureE.GeometricModels
