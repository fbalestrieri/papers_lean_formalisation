import ConjectureE.SheafLift.LowDegreeDescent

/-! # A generator of the roots of unity on connected charts -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Boundary
open LowDegree
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace
variable {k : Type} [Field k]

open Cyclic
variable {U V : X.Etale} {W : Y.Etale}
  [NeZero n] {ζ : k} (h : IsPrimitiveRoot ζ n)

def labels (p : X ⟶ space k) (h : IsPrimitiveRoot ζ n) (U : X.Etale) :
    ZMod n →+ Sec (μ X n) U where
  toFun := fun g => Cyclic.shift p h (Multiplicative.ofAdd g) U
  map_zero' := shift_one p h U
  map_add' _ _ := shift_mul p h _ _ U

theorem labels_res (p : X ⟶ space k) (h : IsPrimitiveRoot ζ n) (g : ZMod n)
    (j : V ⟶ U) : res _ j (labels p h U g) = labels p h V g :=
  shift_res p h _ j

theorem labels_pull (p : X ⟶ space k) (h : IsPrimitiveRoot ζ n)
    (f : Y ⟶ X) (i : W.left ⟶ U.left) (hi : i ≫ U.hom = W.hom ≫ f) (g : ZMod n) :
    pull f (inverseImageRoots f n) i hi (labels p h U g) = labels (f ≫ p) h W g := by
  let l := Multiplicative.ofAdd g
  apply rootUnit_injective n
  apply Units.ext
  change (rootUnit n ((rootsMap n f i hi).coeff (Cyclic.shift p h l U))).val =
    (rootUnit n (Cyclic.shift (f ≫ p) h l W)).val
  rw [rootUnit_pull,shift_val]
  change i.appTop.hom (rootUnit n (Cyclic.shift p h l U)).val = _
  rw [shift_val,map_pow]
  congr 1
  apply scalar_natural (U.hom ≫ p) (W.hom ≫ f ≫ p) i (RingHom.id k)
  rw [← Category.assoc,hi,Category.assoc,show spec (RingHom.id k) = 𝟙 _ from Spec.map_id _,
    Category.comp_id]

theorem labels_injective (p : X ⟶ space k) (h : IsPrimitiveRoot ζ n) (U : X.Etale)
    [Nonempty U.left] : Function.Injective (labels p h U) :=
  fun _ _ he => Multiplicative.ofAdd.injective (shift_injective p h U he)

theorem labels_surjective (p : X ⟶ space k) (h : IsPrimitiveRoot ζ n) (U : X.Etale)
    [AlgebraicGeometry.IsIntegral U.left] : Function.Surjective (labels p h U) := by
  intro a
  haveI : Nonempty (⊤ : U.left.Opens) := by simp
  haveI : IsDomain Γ(U.left,⊤) := by infer_instance
  let s : k →+* Γ(U.left,⊤) := scalar (U.hom ≫ p)
  let u := rootUnit n a
  have he : (↑u : Γ(U.left,⊤)) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val,rootUnit_pow]; rfl
  obtain ⟨m,hm,em⟩ := (h.map_of_injective s.injective).eq_pow_of_pow_eq_one he
  refine ⟨m,rootUnit_injective n U (Units.ext ?_)⟩
  change (rootUnit n (Cyclic.shift p h (Multiplicative.ofAdd (m : ZMod n)) U)).val = _
  rw [shift_val,show digit (Multiplicative.ofAdd (m : ZMod n)) = m from ZMod.val_natCast_of_lt hm]
  exact em

end
end ConjectureE.SheafLift.Boundary
