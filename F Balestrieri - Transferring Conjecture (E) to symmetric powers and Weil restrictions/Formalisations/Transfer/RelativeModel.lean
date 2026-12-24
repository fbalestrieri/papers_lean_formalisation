import Transfer.RelativeAdjunction

/-! # The restriction of a family along a constant extension

Pull back the restriction of the parameter map to the diagonal in the
restriction of the base. We record the simultaneous lifting property,
so the resulting scheme can also be used on a single special fibre.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveWeil
open WeilAffine ZeroCycles WeilEvaluation
open scoped TensorProduct
noncomputable section

namespace ConjectureE.Transfer.Weil.Relative

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {Z D Y T S U : Scheme.{0}}

variable (d : D ⟶ Spec (.of k)) (f : Z ⟶ scalarExtension K d)

structure Model where
  obj : Scheme.{0}
  [affine : IsAffine obj]
  r : obj ⟶ D
  ev : scalarExtension K (r ≫ d) ⟶ Z
  triangle : ev ≫ f = relativeMap K d r rfl
  represents : ∀ {T : Scheme.{0}} {s : T ⟶ Spec (.of k)}
    (a : OverHom s d) (w : scalarExtension K s ⟶ Z), w ≫ f = (extend K a).val →
    ∃! x : OverHom s (r ≫ d), x.val ≫ r = a.val ∧ (extend K x).val ≫ ev = w

attribute [instance] Model.affine

variable (R : Restriction k (f ≫ extensionStructure K d)) (A : Restriction k (extensionStructure K d))

def adjoint {p : Z ⟶ Spec (.of K)} (W : Restriction k p)
    {s : T ⟶ Spec (.of k)} (w : OverHom (extensionStructure K s) p) : OverHom s W.base :=
  ((W.represents s).2 w).choose

theorem special_adjoint {p : Z ⟶ Spec (.of K)} (W : Restriction k p)
    {s : T ⟶ Spec (.of k)} (w : OverHom (extensionStructure K s) p) :
    special W.eval (adjoint W w) = w := ((W.represents s).2 w).choose_spec

def induced : OverHom R.base A.base :=
  adjoint A ⟨R.eval.val ≫ f, (Category.assoc ..).trans R.eval.property⟩

def diagonal : OverHom d A.base :=
  adjoint A ⟨𝟙 _,Category.id_comp _⟩

theorem compatible {s : T ⟶ Spec (.of k)} (x : OverHom s R.base) (a : OverHom s d) :
    x.val ≫ (induced d f R A).val = a.val ≫ (diagonal d A).val ↔
      (special R.eval x).val ≫ f = (extend K a).val := by
  let u := overComp x (induced d f R A)
  let v := overComp a (diagonal d A)
  have he : special A.eval u = special A.eval v ↔
      (special R.eval x).val ≫ f = (extend K a).val := by
    unfold u v induced diagonal
    rw [special_natural,special_natural,special_adjoint,special_adjoint]
    rw [Subtype.ext_iff]
    change _ ≫ _ ≫ f = _ ≫ 𝟙 _ ↔ (_ ≫ _) ≫ f = _
    rw [Category.assoc,Category.comp_id]
  constructor
  · intro h
    exact he.mp (congrArg (special A.eval) (show u = v from Subtype.ext h))
  intro h
  exact congrArg Subtype.val ((A.represents s).1 (he.mpr h))

/-- This construction needs affineness of the base and of its two
restrictions. No smoothness assumption is used. -/
def modelOf [IsAffine D] : Model d f := by
  let g := (induced d f R A).val
  let h := (diagonal d A).val
  let r := pullback.snd g h
  let z : OverHom (r ≫ d) R.base :=
    ⟨pullback.fst g h,by
      rw [← (induced d f R A).property,← Category.assoc]
      change (pullback.fst g h ≫ g) ≫ A.base = _
      rw [pullback.condition,Category.assoc]
      exact congrArg (r ≫ ·) (diagonal d A).property⟩
  let e := special R.eval z
  have ht : e.val ≫ f = relativeMap K d r rfl :=
    (compatible d f R A z (localTest d r)).mp pullback.condition
  haveI : IsAffine (pullback g h) := isAffine_of_isAffineHom r
  refine {
    obj := pullback g h
    r := r
    ev := e.val
    triangle := ht
    represents := ?_ }
  intro T s a w hw
  let y : OverHom (extensionStructure K s) (f ≫ extensionStructure K d) :=
    ⟨w,by rw [← Category.assoc,hw,(extend K a).property]⟩
  let l := adjoint R y
  have el : special R.eval l = y := special_adjoint R y
  have c : l.val ≫ g = a.val ≫ h :=
    (compatible d f R A l a).mpr (by rw [el]; exact hw)
  let x : OverHom s (r ≫ d) :=
    ⟨pullback.lift l.val a.val c,by rw [← Category.assoc,pullback.lift_snd]; exact a.property⟩
  have hx : overComp x z = l := Subtype.ext (pullback.lift_fst ..)
  refine ⟨x,⟨pullback.lift_snd ..,?_⟩,?_⟩
  · have eq := special_natural R.eval x z
    rw [hx,el] at eq
    exact congrArg Subtype.val eq.symm
  intro u hu
  have H : overComp u z = l := by
    apply (R.represents s).1
    rw [special_natural,el]
    exact Subtype.ext hu.2
  exact Subtype.ext (pullback.hom_ext
    ((congrArg Subtype.val H).trans (pullback.lift_fst ..).symm)
    (hu.1.trans (pullback.lift_snd ..).symm))

def model [IsAffine D] [IsAffine Z] {ι : Type} [Fintype ι] (b : Module.Basis ι k K) : Model d f := by
  haveI : IsAffineHom (extensionStructure K d) := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback d (fieldExtensionMap K)) (isAffineHom_of_isAffine d)
  haveI : IsAffine (scalarExtension K d) := isAffine_of_isAffineHom (extensionStructure K d)
  exact modelOf d f (restriction b (f ≫ extensionStructure K d))
    (restriction b (extensionStructure K d))

end ConjectureE.Transfer.Weil.Relative
