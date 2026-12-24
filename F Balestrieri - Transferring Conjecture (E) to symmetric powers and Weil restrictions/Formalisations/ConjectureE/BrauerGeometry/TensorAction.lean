import ConjectureE.BrauerGeometry.FibreComparisonAction

/-! # Projective coordinates under the comparison of quotient lines -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight.Fibre
open SheafLift SheafLift.RootTrace Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n : ℕ}
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

variable {F L K M : Type} [Field F] [Field L] [Field K] [Field M]
    [Algebra F L] [Algebra F K] [Algebra F M]
    {y : space F ⟶ X} {A : Trivialization y z} {E : Twisted z ⊤ 1}
    {P Q T U : Point A L}

open Twist.Veronese
variable {D : Coordinates E} {m : ℕ} (H : Frame D m)

/-- The projective coordinates on the original frame, evaluated on a
functional in the fibre over a finer tagged probe. -/
def vector (P : Point A L) (j : Twist.Arrow H.pt P.C.a) (v : Dual E P) : Fin (D.d+1) → L :=
  values D (H.l 0) (restrictForm j (τ := P.scalar) rfl v)

theorem vector_eq (P : Point A L) (j : Twist.Arrow H.pt P.C.a) (v : Dual E P) :
    vector H P j v =
      values D (H.l 0) (evalBasis H.e (P.scalar.comp j.hom) (coordinates E P j H.e v)) := by
  have he : evalBasis H.e (P.scalar.comp j.hom) (coordinates E P j H.e v) =
      restrictForm j (τ := P.scalar) rfl v :=
    evalBasis_uniq H.e (restrictForm j (τ := P.scalar) rfl v)
  rw [he];rfl

theorem vector_change (P : Point A L) (j : Twist.Arrow H.pt P.C.a)
    (a : L →ₐ[F] K) (v : Dual E P) (i : Fin (D.d+1)) :
    vector H (P.extend a) j (change E P a v) i = a (vector H P j v i) := by
  let w := restrictForm j (τ := P.scalar) rfl v
  let u := restrictForm j (τ := (P.extend a).scalar) rfl (change E P a v)
  have he := values_change D (H.l 0) w u a.toRingHom rfl 1 (fun _ => (one_mul _).symm) i
  rw [one_pow,one_mul] at he
  exact he

theorem vector_refine (j : Twist.Arrow H.pt P.C.a) (u : Arrow P T)
    (l : Module.Basis (Fin 1) T.C.a.R (D.L.obj T.C.a)) :
    ∃ c : Lˣ, ∀ (v : Dual E T) (i : Fin (D.d+1)),
      vector H P j (u.restrict E v) i = c.val * values D (l 0) v i := by
  let g := j.trans u.g.twist
  have he : T.scalar.comp g.hom = P.scalar.comp j.hom := by
    change T.scalar.comp (u.g.twist.hom.comp j.hom) = _
    rw [← RingHom.comp_assoc,u.scalar_comp]
  obtain ⟨r,hr⟩ := values_along (D := D) g he H.l l
  refine ⟨u.factor⁻¹ ^ n * r⁻¹,fun v i => ?_⟩
  let w := restrictForm g he v
  let w' := restrictForm j (τ := P.scalar) rfl (u.restrict E v)
  have hv (x) : w' x = (u.factor⁻¹).val * RingHom.id L (w x) := by
    change u.restrict E v (E.map j x) = (u.factor⁻¹).val * v (E.map (j.trans u.g.twist) x)
    rw [Arrow.restrict_apply, E.comp]
  have e := values_change D (H.l 0) w w' (RingHom.id L) rfl _ hv i
  rw [Units.val_mul,Units.val_pow_eq_pow_val,hr w v (fun _ => rfl),mul_assoc,
    Units.inv_mul_cancel_left]
  exact e

/-- A comparison through any common refinement acts on all the
homogeneous coordinates by one scalar, independent of the functional. -/
theorem vector_compare_of_restrict (j : Twist.Arrow H.pt P.C.a) (k : Twist.Arrow H.pt Q.C.a)
    (u : Arrow P T) (v : Arrow Q T) {b : Dual E P → Dual E Q}
    (h : ∀ w, b (u.restrict E w) = v.restrict E w) :
    ∃ c : Lˣ, ∀ (w : Dual E P) (i : Fin (D.d+1)),
      vector H Q k (b w) i = c.val * vector H P j w i := by
  let l := alongBasis (j.trans u.g.twist) H.l
  obtain ⟨r,hr⟩ := vector_refine H j u l
  obtain ⟨s,hs⟩ := vector_refine H k v l
  refine ⟨s * r⁻¹,fun w i => ?_⟩
  obtain ⟨a,rfl⟩ := (u.restrict E).surjective w
  rw [h,hs,hr,Units.val_mul,mul_assoc,Units.inv_mul_cancel_left]

theorem vector_compare [IsAlgClosed L] (P Q : Point A L)
    (j : Twist.Arrow H.pt P.C.a) (k : Twist.Arrow H.pt Q.C.a) :
    ∃ c : Lˣ, ∀ (w : Dual E P) (i : Fin (D.d+1)),
      vector H Q k (compare E P Q w) i = c.val * vector H P j w i := by
  obtain ⟨T,⟨u⟩,⟨v⟩⟩ := common P Q
  exact vector_compare_of_restrict H j k u v (compare_restrict E u v)

/-- In a single projective frame the semilinear action multiplies the
evaluated tensor coordinates by a common unit depending only on σ. -/
theorem tensor_action [IsAlgClosed L] (P : Point A L) (j : Twist.Arrow H.pt P.C.a)
    (σ : Gal(L/F)) :
    ∃ c : Lˣ, ∀ x i,
      values D (H.l 0) (evalBasis H.e (P.scalar.comp j.hom) (coordinateAction E P j H.e σ x)) i =
        c.val * σ (values D (H.l 0) (evalBasis H.e (P.scalar.comp j.hom) x) i) := by
  obtain ⟨c,hc⟩ := vector_compare H (P.conjugate σ) P j j
  refine ⟨c,fun x i => ?_⟩
  obtain ⟨w,rfl⟩ := (coordinates E P j H.e).surjective x
  rw [coordinateAction_coordinates, ← vector_eq, ← vector_eq, action,hc]
  exact congrArg (c.val * ·) (vector_change H P j σ.toAlgHom w i)

end
end ConjectureE.Gabber.Twist.Weight.Fibre
