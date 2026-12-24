import Transfer.RelativeUnion

/-! Finite flat families on the affine line, including nonintegral total spaces. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveWeil
open ConjectureEGeometry.FlatCurvePullback ConjectureEGeometry.EtaleCurvePullback
open ConjectureE.ZeroCycle
open scoped Polynomial
open scoped TensorProduct
noncomputable section

namespace ConjectureE.Transfer.Weil.Relative

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {Z D Y T S U : Scheme.{0}}

open ConjectureE.Family
attribute [local instance] line_ft parameter_finite parameter_flat at_closed
  ZeroCycle.finite_over_base

variable {X : Scheme.{0}} {p : X ⟶ Spec (.of K)}

/-- A section of one leg of a fibre product cuts out the other factor. -/
theorem section_slice {q : Z ⟶ S} {r : Y ⟶ S} {m : T ⟶ Z} {n : T ⟶ Y}
    (sq : IsPullback m n q r) (s : S ⟶ Y) (hs : s ≫ r = 𝟙 _) :
    ∃ i : Z ⟶ T, i ≫ m = 𝟙 _ ∧ i ≫ n = q ≫ s ∧ IsPullback q i s n := by
  let i := sq.lift (𝟙 _) (q ≫ s) (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id])
  have hi : i ≫ m = 𝟙 _ := sq.lift_fst _ _ _
  have hn : i ≫ n = q ≫ s := sq.lift_snd _ _ _
  refine ⟨i, hi, hn, IsPullback.of_bot ?_ hn.symm sq.flip⟩
  rw [hi, hs]
  exact IsPullback.of_vert_isIso ⟨by simp⟩

structure Moving {K : Type} [Field K] {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) where
  obj : Scheme.{0}
  f : obj ⟶ line K
  [finite : IsFinite f]
  [flat : Flat f]
  g : obj ⟶ X
  comm : g ≫ p = f ≫ lineBase K

attribute [instance] Moving.finite Moving.flat

namespace Moving

instance ft (A : Moving p) : LocallyOfFiniteType A.g := by
  haveI : LocallyOfFiniteType (A.g ≫ p) := by rw [A.comm]; infer_instance
  exact locallyOfFiniteType_of_comp A.g p

instance jac (A : Moving p) : JacobsonSpace A.obj :=
  LocallyOfFiniteType.jacobsonSpace (A.f ≫ lineBase K)

def out [LocallyOfFiniteType p] (A : Moving p) (t : K) : ZeroCycle X :=
  letI := LocallyOfFiniteType.jacobsonSpace p
  push A.g (pullCycles A.f (atCycle t))

def add (A B : Moving p) : Moving p where
  obj := A.obj ⨿ B.obj
  f := coprod.desc A.f B.f
  flat := desc_flat _ _
  g := coprod.desc A.g B.g
  comm := by ext1 <;> simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, A.comm, B.comm]

theorem out_add [LocallyOfFiniteType p] (A B : Moving p) (t : K) :
    (add A B).out t = A.out t + B.out t := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := inl_closed A.obj B.obj
  letI := inr_closed A.obj B.obj
  letI : JacobsonSpace (A.obj ⨿ B.obj : Scheme) := (add A B).jac
  haveI : LocallyOfFiniteType (coprod.desc A.g B.g) := (add A B).ft
  unfold out
  change push (coprod.desc A.g B.g) (pullCycles (coprod.desc A.f B.f) _) = _
  rw [pull_union, map_add, ← push_eq_pushforward, ← push_eq_pushforward, ← push_comp,
    ← push_comp, push_congr (coprod.inl_desc _ _), push_congr (coprod.inr_desc _ _)]

theorem constant_point [LocallyOfFiniteType p] (x : ClosedPoint X) :
    ∃ A : Moving p, ∀ t, A.out t = point x := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  let E := X.residueField x.val
  letI : Algebra K E := (residueMap p x.val).toAlgebra
  letI : Module.Finite K E := residueMap_finite p x
  let v : Spec (.of E) ⟶ X := X.fromSpecResidueField x.val
  letI : IsClosedImmersion v := isClosed_singleton_iff_isClosedImmersion.mp x.property
  let q := toBase K E
  letI : Flat q := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let m := pullback.fst q (lineBase K)
  let n := pullback.snd q (lineBase K)
  let A : Moving p := {
    obj := pullback q (lineBase K)
    f := n
    g := m ≫ v
    comm := by rw [Category.assoc, show v ≫ p = q from residue_over_base p x]; exact pullback.condition }
  refine ⟨A, fun t => ?_⟩
  obtain ⟨i, hi, _, sq⟩ := section_slice (IsPullback.of_hasPullback q (lineBase K))
    (atMap t) (at_base t)
  letI : IsClosedImmersion i := MorphismProperty.of_isPullback sq inferInstance
  letI : JacobsonSpace (pullback q (lineBase K) : Scheme) := A.jac
  have he : i ≫ (m ≫ v) = v := by rw [← Category.assoc, hi, Category.id_comp]
  change push (m ≫ v) (pullCycles n (ZeroCycles.pushforward (atMap t) (point (specPoint K)))) = _
  rw [pull_closed_push _ _ _ _ sq, ← push_eq_pushforward, ← push_comp, push_congr he,
    pull_specPoint, fundamental_field]
  exact of_residue_point p x

/-- Adding an arbitrary effective constant cycle preserves finite flat representability. -/
theorem pad [LocallyOfFiniteType p] (c : ZeroCycle X) (hc : c ∈ effective X) :
    ∀ A : Moving p, ∃ B : Moving p, ∀ t, B.out t = A.out t + c := by
  refine AddSubmonoid.closure_induction (s := Set.range point)
    (motive := fun c _ => ∀ A : Moving p, ∃ B : Moving p, ∀ t, B.out t = A.out t + c)
    ?_ ?_ ?_ hc
  · rintro _ ⟨x, rfl⟩ A
    obtain ⟨B, hB⟩ := constant_point (p := p) x
    exact ⟨A.add B, fun t => by rw [out_add, hB]⟩
  · exact fun A => ⟨A, fun t => (add_zero _).symm⟩
  · intro x y _ _ hx hy A
    obtain ⟨B, hB⟩ := hx A
    obtain ⟨C, hC⟩ := hy B
    exact ⟨C, fun t => by rw [hC, hB, add_assoc]⟩

/-- Realise a free family in the intrinsic form. -/
def ofAlgebra {B : Type} [CommRing B] [Algebra K[X] B]
    [Module.Finite K[X] B] [Module.Free K[X] B]
    (v : Spec (.of B) ⟶ X) (h : v ≫ p = base K B) : Moving p where
  obj := Spec (.of B)
  f := parameter K B
  g := v
  comm := h

theorem out_ofAlgebra [LocallyOfFiniteType p] {B : Type} [CommRing B] [Algebra K[X] B]
    [Module.Finite K[X] B] [Module.Free K[X] B]
    (v : Spec (.of B) ⟶ X) (h : v ≫ p = base K B) (t : K) :
    (ofAlgebra v h).out t = fiber p v h t :=
  (fiber_eq_push_pull p v h t).symm

/-- Finite flat over the polynomial PID is finite free, even for a
nonreduced or disconnected family. -/
theorem toAlgebra [LocallyOfFiniteType p] (A : Moving p) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K[X] B)
      (_ : Module.Finite K[X] B) (_ : Module.Free K[X] B)
      (u : Spec (.of B) ⟶ X) (hu : u ≫ p = base K B),
      ∀ t, A.out t = fiber p u hu t := by
  letI : IsAffine A.obj := isAffine_of_isAffineHom A.f
  let B := Γ(A.obj, ⊤)
  let e := A.obj.isoSpec.symm
  let φ := Spec.preimage (e.hom ≫ A.f)
  letI : Algebra K[X] B := φ.hom.toAlgebra
  have he : e.hom ≫ A.f = parameter K B := (Spec.map_preimage _).symm
  haveI : IsFinite (parameter K B) := he ▸ inferInstanceAs (IsFinite (e.hom ≫ A.f))
  haveI : Flat (parameter K B) := he ▸ inferInstanceAs (Flat (e.hom ≫ A.f))
  haveI : Module.Finite K[X] B := (IsFinite.SpecMap_iff φ).mp inferInstance
  haveI : Module.Flat K[X] B := RingHom.flat_algebraMap_iff.mp
    (Flat.SpecMap_iff.mp (inferInstanceAs (Flat (parameter K B))))
  haveI : Module.Free K[X] B := Module.free_of_finite_type_torsion_free'
  have hu : (e.hom ≫ A.g) ≫ p = base K B := by
    rw [Category.assoc, A.comm, ← Category.assoc, he]
    rfl
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, e.hom ≫ A.g, hu, fun t => ?_⟩
  letI := LocallyOfFiniteType.jacobsonSpace p
  rw [fiber_eq_push_pull, push_comp]
  exact congrArg (push A.g) (push_iso_pull _ _ _ he (atCycle t)).symm

end Moving
end ConjectureE.Transfer.Weil.Relative
