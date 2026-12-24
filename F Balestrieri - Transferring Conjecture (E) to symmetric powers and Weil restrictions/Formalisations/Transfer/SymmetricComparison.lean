import Transfer.SymmetricPurity
import Transfer.BrauerDescent

/-! # Brauer comparison on a prescribed common open
The map is uniquely fixed by the restriction equation on that open.
This gives a comparison of the actual groups and of the quotients by constants. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
open ConjectureEGeometry.WeilEvaluation
namespace ConjectureE.Transfer.Symmetric
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic SheafLift
open Infinitesimal BrauerGeometry.Trace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  {X Y S T : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k}

structure Bridge (p : X ⟶ space k) (q : Y ⟶ space k) where
  obj : Scheme.{0}
  [inhabited : Nonempty obj]
  left : obj ⟶ X
  right : obj ⟶ Y
  [leftOpen : IsOpenImmersion left]
  [rightOpen : IsOpenImmersion right]
  comm : right ≫ q = left ≫ p

attribute [instance] Bridge.inhabited Bridge.leftOpen Bridge.rightOpen

namespace Bridge
variable (C : Bridge p q)

def change (L : Type) [Field L] [Algebra k L] :
    Bridge (structureMap L p) (structureMap L q) where
  obj := extended L (C.left ≫ p)
  inhabited := by
    haveI : Surjective (toBase k L) := ⟨Function.surjective_to_subsingleton _⟩
    exact ⟨((pullback.fst (C.left ≫ p) (toBase k L)).surjective
      (Classical.arbitrary C.obj)).choose⟩
  left := extendMap L (C.left ≫ p) p C.left rfl
  right := extendMap L (C.left ≫ p) q C.right C.comm
  leftOpen := MorphismProperty.of_isPullback (extendMap_square L _ p C.left rfl).flip C.leftOpen
  rightOpen := MorphismProperty.of_isPullback (extendMap_square L _ q C.right C.comm).flip C.rightOpen
  comm := by rw [extendMap_snd, extendMap_snd]

omit [NumberField k] [NumberField L] in
theorem change_left : (C.change L).left ≫ ZeroCycle.projection L p =
    ZeroCycle.projection L (C.left ≫ p) ≫ C.left := extendMap_fst L _ p C.left rfl

omit [NumberField k] [NumberField L] in
theorem change_right : (C.change L).right ≫ ZeroCycle.projection L q =
    ZeroCycle.projection L (C.left ≫ p) ≫ C.right := extendMap_fst L _ q C.right C.comm

variable (hp : Variety p) (hq : Variety q) (van : FirstZeros p)

include C hp hq van in
theorem exists_equiv :
    ∃ e : Br X ≃+ Br Y, ∀ b, brauerPullback C.right (e b) = brauerPullback C.left b := by
  haveI := hp.proper p
  haveI := hq.proper q
  haveI := hp.integral p
  haveI := hq.integral q
  haveI := hp.smooth
  haveI := hq.smooth
  have hq' := first_birational p hp van C.left q hq C.right C.comm
  choose e he using pull_rational q hq hq' C.right p C.left C.comm.symm
  choose d hd using pull_rational p hp van C.left q C.right C.comm
  have hX := open_brauer_injective p C.left
  have hY := open_brauer_injective q C.right
  refine ⟨{ toFun := e, invFun := d, left_inv := ?_, right_inv := ?_, map_add' := ?_ }, he⟩
  · intro b
    apply hX
    rw [hd, he]
  · intro b
    apply hY
    rw [he, hd]
  · intro a b
    apply hY
    rw [he, map_add, map_add, he, he]

def compare : Br X ≃+ Br Y := (C.exists_equiv hp hq van).choose

theorem restrict_compare (b : Br X) :
    brauerPullback C.right (C.compare hp hq van b) = brauerPullback C.left b :=
  (C.exists_equiv hp hq van).choose_spec b

theorem compare_constant (b : FieldBr k) :
    C.compare hp hq van (brauerPullback p b) = brauerPullback q b := by
  haveI := hq.integral q
  haveI := hq.smooth
  apply open_brauer_injective q C.right
  rw [restrict_compare, ← AddMonoidHom.comp_apply, ← brauerPullback_comp,
    ← AddMonoidHom.comp_apply, ← brauerPullback_comp, C.comm]

theorem compare_constants :
    (Br₀ p).map (C.compare hp hq van).toAddMonoidHom = Br₀ q := by
  ext b
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (C.compare_constant hp hq van a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, C.compare_constant hp hq van a⟩

def compareModulo : ModuloConstants p ≃+ ModuloConstants q :=
  QuotientAddGroup.congr (Br₀ p) (Br₀ q) (C.compare hp hq van) (C.compare_constants hp hq van)

end Bridge

omit [NumberField k] [NumberField L] in
theorem first_extend [Module.Finite k L] (van : FirstZeros p) : FirstZeros (structureMap L p) :=
  fun _ hn => first_zero_over p (IsAlgClosed.lift : L →ₐ[k] AlgebraicClosure k) (van _ hn)

end
end ConjectureE.Transfer.Symmetric
