import ConjectureE.ComparisonTheory.GodementGerms
import ConjectureE.GeometricCohomology.Restriction.Support

/-! # The singular cochain sheaves with arbitrary commutative coefficients -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

open CategoryTheory TopologicalSpace Lefschetz.Support
open Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial

namespace Co

variable {X Y Z : TopCat.{0}} {x y : X} {K L : Type} [CommRing K] [CommRing L]
    {n m : ℕ}

def localZero (K : Type) [CommRing K] (n : ℕ) (x : X) : AddSubgroup (SC X K n) where
  carrier := {u | x ∉ supp u}
  zero_mem' := by change x ∉ supp (0 : SC X K n); rw [supp_zero]; exact Set.notMem_empty _
  add_mem' := fun {a b} ha hb h => (supp_add a b h).elim ha hb
  neg_mem' := by
    intro u hu
    change x ∉ supp (-u)
    rw [← neg_one_smul K u]
    exact fun h => hu (supp_smul _ _ h)

theorem open_zero (X : TopCat.{0}) (K : Type) [CommRing K] (n : ℕ) :
    System.OpenKernel (X := X) (localZero K n) :=
  fun _ u hu => (closed u).isOpen_compl.eventually_mem hu

abbrev co (X : TopCat.{0}) (K : Type) [CommRing K] (n : ℕ) :=
  System.germs (open_zero X K n)

abbrev take (X : TopCat.{0}) (K : Type) [CommRing K] (n : ℕ) :=
  System.takeGerms (open_zero X K n)

abbrev germ (x : X) (K : Type) [CommRing K] (n : ℕ) : SC X K n →+ (co X K n).G x :=
  System.atPoint (localZero K n) x

theorem germ_surj (x : X) (K : Type) [CommRing K] (n : ℕ) :
    Function.Surjective (germ x K n) := QuotientAddGroup.mk'_surjective _

theorem germ_zero (x : X) (u : SC X K n) : germ x K n u = 0 ↔
    ∃ U, IsOpen U ∧ x ∈ U ∧ Lefschetz.Support.Vanishes u U :=
  (QuotientAddGroup.eq_zero_iff u).trans outside

theorem germ_eq (x : X) (u v : SC X K n) :
    germ x K n u = germ x K n v ↔
      ∃ U, IsOpen U ∧ x ∈ U ∧ cut (sub U) K n u = cut (sub U) K n v := by
  rw [← sub_eq_zero,← map_sub,germ_zero]
  simp only [Lefschetz.Support.Vanishes,map_sub,sub_eq_zero]

def diff (X : TopCat.{0}) (K : Type) [CommRing K] (n : ℕ) :
    System.Hom (co X K n) (co X K (n+1)) id :=
  System.germMap _ _ continuous_id (d (chains X) K n (n+1)).toAddMonoidHom
    (fun _ u hu h => hu (supp_deriv u h))

theorem germ_diff (x : X) (u : SC X K n) :
    (diff X K n).app x (germ x K n u) = germ x K (n+1) (deriv u) := rfl

theorem square_zero (x : X) (v : (co X K n).G x) :
    (diff X K (n+1)).app x ((diff X K n).app x v) = 0 := by
  obtain ⟨u,rfl⟩ := germ_surj x K n v
  rw [germ_diff,germ_diff,show deriv (deriv u) = 0 from d_d u _ _,map_zero]

abbrev Zs (X : TopCat.{0}) (K : Type) [CommRing K] (n : ℕ) := System.Ker (diff X K n)

abbrev inc (X : TopCat.{0}) (K : Type) [CommRing K] (n : ℕ) :=
  System.incl (diff X K n)

def step (X : TopCat.{0}) (K : Type) [CommRing K] (n : ℕ) :
    System.Hom (co X K n) (Zs X K (n+1)) id :=
  System.intoKer _ (diff X K n) square_zero

def changeCo (f : Y ⟶ X) (φ : K →+* L) (n : ℕ) :
    System.Hom (co X K n) (co Y L n) f :=
  System.germMap _ _ f.hom.continuous (cochainMap (push f) φ n).toAddMonoidHom (by
    intro y u hu
    obtain ⟨U,hU,hy,h⟩ := outside.mp hu
    refine outside.mpr ⟨_,hU.preimage f.hom.continuous,hy,(vanishes_iff _ _).mpr ?_⟩
    intro σ hσ
    change φ (cut f K n u (simplex (Sing Y) σ)) = 0
    rw [cut_apply,(vanishes_iff _ _).mp h (image f σ) (fun t => hσ t),map_zero])

theorem change_germ (f : Y ⟶ X) (φ : K →+* L) (n : ℕ) (y : Y) (u : SC X K n) :
    (changeCo f φ n).app y (germ (f y) K n u) =
      germ y L n (cochainMap (push f) φ n u) := rfl

theorem change_diff (f : Y ⟶ X) (φ : K →+* L) (n : ℕ) (y : Y)
    (u : (co X K n).G (f y)) :
    (diff Y L n).app y ((changeCo f φ n).app y u) =
      (changeCo f φ (n+1)).app y ((diff X K n).app (f y) u) := by
  obtain ⟨u,rfl⟩ := germ_surj (f y) K n u
  rw [change_germ,germ_diff,germ_diff,change_germ,deriv,d_map]

def changeZ (f : Y ⟶ X) (φ : K →+* L) (n : ℕ) :
    System.Hom (Zs X K n) (Zs Y L n) f :=
  System.intoKer _ ((inc X K n).thenMap (changeCo f φ n)) (by
    intro y v
    change (diff Y L n).app y ((changeCo f φ n).app y v.val) = 0
    rw [change_diff,show (diff X K n).app _ v.val = 0 from v.property,map_zero])

theorem change_step (f : Y ⟶ X) (φ : K →+* L) (n : ℕ) :
    (step X K n).thenMap (changeZ f φ (n+1)) = (changeCo f φ n).thenMap (step Y L n) := by
  apply System.Hom.ext
  funext y
  apply AddMonoidHom.ext
  intro v
  exact Subtype.ext (change_diff f φ n y v).symm

end Co

end Godement

end
end ConjectureE.GeometricCohomology
