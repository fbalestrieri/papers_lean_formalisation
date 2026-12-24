import ConjectureE.SheafLift.PointedTorsors

/-! # Cyclic coordinates on the small étale sheaf of roots of unity -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

namespace Cyclic
variable {k : Type} [Field k] {X : Scheme.{0}} {U V : X.Etale}
  {n : ℕ} [NeZero n] (p : X ⟶ space k) {ζ : k} (h : IsPrimitiveRoot ζ n)

omit [NeZero n] in
theorem root_add (a b : Sec (rootsOfUnity X n) V) :
    rootUnit n (a+b) = rootUnit n a * rootUnit n b := by
  unfold rootUnit
  rw [map_add,map_add]
  rfl

omit [NeZero n] in
theorem root_zero (V : X.Etale) : rootUnit n (0 : Sec (rootsOfUnity X n) V) = 1 := by
  unfold rootUnit
  rw [map_zero,map_zero]
  rfl

include h in
theorem has_shift (g : Label n) (V : X.Etale) :
    ∃ a : Sec (rootsOfUnity X n) V,
      (rootUnit n a).val = scalar (V.hom ≫ p) ζ ^ digit g := by
  let u := Units.map (scalar (V.hom ≫ p)).toMonoidHom (Units.mk0 ζ (h.ne_zero (NeZero.ne n)))
  have e : u ^ n = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change scalar (V.hom ≫ p) ζ ^ n = 1
    rw [← map_pow,h.pow_eq_one,map_one]
  obtain ⟨a,ha⟩ := of_rootUnit (T := V) n (u ^ digit g)
    (by rw [← pow_mul,mul_comm,pow_mul,e,one_pow])
  exact ⟨a,by rw [ha,Units.val_pow_eq_pow_val]; rfl⟩

def shift (g : Label n) (V : X.Etale) : Sec (rootsOfUnity X n) V :=
  (has_shift p h g V).choose

theorem shift_val (g : Label n) (V : X.Etale) :
    (rootUnit n (shift p h g V)).val = scalar (V.hom ≫ p) ζ ^ digit g :=
  (has_shift p h g V).choose_spec

theorem shift_res (g : Label n) (j : U ⟶ V) :
    res _ j (shift p h g V) = shift p h g U := by
  apply rootUnit_injective n
  apply Units.ext
  rw [rootUnit_res,shift_val]
  change j.left.appTop.hom (rootUnit n (shift p h g V)).val = _
  rw [shift_val,map_pow]
  congr 1
  apply scalar_natural (V.hom ≫ p) (U.hom ≫ p) j.left (RingHom.id k)
  rw [← Category.assoc,MorphismProperty.Over.w]
  rw [show spec (RingHom.id k) = 𝟙 _ from Spec.map_id _,Category.comp_id]

theorem shift_one (V : X.Etale) : shift p h 1 V = 0 := by
  apply rootUnit_injective n
  apply Units.ext
  rw [shift_val,root_zero,show digit (1 : Label n) = 0 from ZMod.val_zero,pow_zero]
  rfl

theorem shift_mul (g l : Label n) (V : X.Etale) :
    shift p h (g*l) V = shift p h g V + shift p h l V := by
  apply rootUnit_injective n
  apply Units.ext
  rw [root_add,Units.val_mul,shift_val,shift_val,shift_val,← pow_add,← carry_eq,
    pow_add,pow_mul,← map_pow (scalar (V.hom ≫ p)) ζ n,h.pow_eq_one,map_one,one_pow,mul_one]

theorem shift_injective (V : X.Etale) [Nonempty V.left] :
    Function.Injective (fun g => shift p h g V) := by
  haveI : Nonempty (⊤ : V.left.Opens) := by simp
  intro g l e
  change shift p h g V = shift p h l V at e
  have a : scalar (V.hom ≫ p) ζ ^ digit g = scalar (V.hom ≫ p) ζ ^ digit l := by
    rw [← shift_val p h,← shift_val p h,e]
  exact Multiplicative.toAdd.injective (ZMod.val_injective n
    ((h.map_of_injective (scalar (V.hom ≫ p)).injective).pow_inj
      g.toAdd.val_lt l.toAdd.val_lt a))

theorem local_shift [Smooth p] (V : X.Etale) (a : Sec (rootsOfUnity X n) V) (x : V.left) :
    ∃ (W : X.Etale) (j : W ⟶ V) (w : W.left), j.left w = x ∧ ∃ g, res _ j a = shift p h g W := by
  haveI := V.prop
  obtain ⟨B,hB,i,hi,w,hw⟩ := integral_chart (V.hom ≫ p) x
  let W : X.Etale := MorphismProperty.Over.mk ⊤ (i ≫ V.hom) (by infer_instance)
  let j : W ⟶ V := MorphismProperty.Over.homMk i rfl
  haveI : AlgebraicGeometry.IsIntegral W.left := (affine_isIntegral_iff B).mpr hB
  haveI : Nonempty (⊤ : W.left.Opens) := by simp
  haveI : IsDomain Γ(W.left,⊤) := by infer_instance
  let s : k →+* Γ(W.left,⊤) := scalar (W.hom ≫ p)
  let u := rootUnit n (res _ j a)
  have he : (↑u : Γ(W.left,⊤)) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val,rootUnit_pow]; rfl
  obtain ⟨m,hm,em⟩ := (h.map_of_injective s.injective).eq_pow_of_pow_eq_one he
  refine ⟨W,j,w,hw,Multiplicative.ofAdd (m : ZMod n),rootUnit_injective n W (Units.ext ?_)⟩
  rw [shift_val,show digit (Multiplicative.ofAdd (m : ZMod n)) = m from ZMod.val_natCast_of_lt hm]
  exact em.symm

end Cyclic

end
end ConjectureE.SheafLift
