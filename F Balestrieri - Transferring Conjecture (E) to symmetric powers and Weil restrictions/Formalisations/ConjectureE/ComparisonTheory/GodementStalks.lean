import ConjectureE.ComparisonTheory.GodementCochains
import ConjectureE.GeometricCohomology.CochainExactness

/-! # Exactness of the singular resolution over a locally contractible space -/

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

theorem cycle_germ {v : (co X K n).G x} (h : (diff X K n).app x v = 0) :
    ∃ (u : SC X K n) (V : Opens X), x ∈ V ∧ deriv (cut (sub V) K n u) = 0 ∧
      germ x K n u = v := by
  obtain ⟨u,rfl⟩ := germ_surj x K n v
  rw [germ_diff,germ_zero] at h
  obtain ⟨V,hV,hx,h⟩ := h
  refine ⟨u,⟨V,hV⟩,hx,?_,rfl⟩
  rw [← cut_deriv]
  exact h

theorem primitive_of_zero (i : Y ⟶ X) (c : cocycles (chains X) K (n+1))
    (h : restrict i K (n+1) (cls c) = 0) : ∃ v : SC Y K n, deriv v = cut i K _ c.val :=
  (cls_zero (cycleMap (push i) (RingHom.id _) (n+1) c)).mp h

theorem cut_primitive {V W : Set X} (x : X) (hw : x ∈ W) (ho : IsOpen W)
    (i : W ⊆ V) (u : SC X K (n+1)) (v : SC (space W) K n)
    (hv : deriv v = cut (incl i) K _ (cut (sub V) K _ u)) :
    ∃ (w : SC X K n), germ x K (n+1) (deriv w) = germ x K (n+1) u := by
  obtain ⟨w,hw'⟩ := extend_singular (i := sub W) (emb W).injective K n v
  change cut (sub W) K n w = v at hw'
  refine ⟨w,(germ_eq _ _ _).mpr ⟨W,ho,hw,?_⟩⟩
  rw [cut_deriv,hw',hv,cut_sub]

theorem null_primitive {V W : Set X} (i : W ⊆ V) (w : space W)
    (y : space V) (H : TopCat.Homotopy (incl i) (constant (space W) y))
    (u : SC (space V) K (n+1)) (hu : deriv u = 0) :
    ∃ v : SC (space W) K n, deriv v = cut (incl i) K _ u :=
  letI : Nonempty (space W) := ⟨w⟩
  primitive_of_zero (incl i) ⟨u,hu⟩
    ((restrict_homotopy H _).trans (constant_zero _ _ _))

theorem contract_set (h : LocallyContractibleSpace X) (x : X) (V : Set X)
    (ho : IsOpen V) (hx : x ∈ V) :
    ∃ (W : Set X) (_ : x ∈ W) (_ : IsOpen W) (i : W ⊆ V) (y : space V),
      Nonempty (TopCat.Homotopy (incl i) (constant (space W) y)) := by
  obtain ⟨W,hw,i,y,H⟩ :=
    SingularSheaf.contract_inclusion (V := (⟨V,ho⟩ : Opens X)) (x := x) h hx
  exact ⟨W,hw,W.isOpen,i,y,H⟩

theorem shrink_primitive (h : LocallyContractibleSpace X) (x : X) (u : SC X K (n+1))
    (V : Set X) (ho : IsOpen V) (hx : x ∈ V) (hv : deriv (cut (sub V) K (n+1) u) = 0) :
    ∃ (w : SC X K n), germ x K (n+1) (deriv w) = germ x K (n+1) u := by
  obtain ⟨W,hw,hw',i,y,⟨H⟩⟩ := contract_set h x V ho hx
  obtain ⟨v,hv'⟩ := null_primitive i ⟨x,hw⟩ y H (cut (sub V) K _ u) hv
  exact cut_primitive x hw hw' i u v hv'

theorem stalk_step (h : LocallyContractibleSpace X) (x : X) (n : ℕ) :
    Function.Surjective ((step X K n).app x) := by
  intro z
  obtain ⟨u,V,hx,hv,he⟩ := cycle_germ (show (diff X K (n+1)).app x z.val = 0 from z.property)
  obtain ⟨w,hw⟩ := shrink_primitive h x u V V.isOpen hx hv
  exact ⟨germ x K n w,Subtype.ext (hw.trans he)⟩

theorem row (h : LocallyContractibleSpace X) (K : Type) [CommRing K] (n : ℕ) :
    System.Exact (inc X K n) (step X K n) where
  inj := System.incl_inj _
  ker x v := by
    constructor
    · intro he
      exact ⟨⟨v,congrArg Subtype.val he⟩,rfl⟩
    · rintro ⟨t,rfl⟩
      exact Subtype.ext t.property
  surj x := stalk_step h x n

def scalar (X : TopCat.{0}) (K : Type) [CommRing K] : K →+ SC X K 0 where
  toFun c := (constZero (Sing X) c).val
  map_zero' := simplex_ext (P := Sing X) (fun σ => assign_simplex _ (fun _ => 0) σ)
  map_add' a b := by
    apply simplex_ext (P := Sing X)
    intro σ
    simp only [constZero,assign_simplex,LinearMap.add_apply]

theorem scalar_apply (a : K) (σ : (Sing X) _⦋0⦌) :
    scalar X K a (simplex (Sing X) σ) = a := assign_simplex _ _ _

def augment (X : TopCat.{0}) (K : Type) [CommRing K] :
    System.Hom (System.constant X K) (Zs X K 0) id :=
  System.intoKer _
    { app := fun x => (germ x K 0).comp (scalar X K)
      reg := by
        intro x s h
        refine ⟨scalar X K (s x),?_⟩
        filter_upwards [h] with y hy
        exact congrArg (fun c => germ y K 0 (scalar X K c)) hy.symm }
    (by
      intro x a
      change germ x K 1 (deriv (scalar X K a)) = 0
      rw [show deriv (scalar X K a) = 0 from (constZero (K := K) (Sing X) a).property,map_zero])

theorem stalk_augment (h : LocallyContractibleSpace X) (x : X) :
    Function.Bijective ((augment X K).app x) := by
  constructor
  · intro a b he
    have e : germ x K 0 (scalar X K a) = germ x K 0 (scalar X K b) := congrArg Subtype.val he
    obtain ⟨V,-,hx,hV⟩ := (germ_eq _ _ _).mp e
    let σ : (Sing (space V)) _⦋0⦌ := ULift.up (constant (Domain 0) (⟨x,hx⟩ : space V))
    have ev := DFunLike.congr_fun hV (simplex (Sing (space V)) σ)
    rwa [cut_apply,cut_apply,scalar_apply,scalar_apply] at ev
  · intro z
    obtain ⟨u,V,hx,hv,he⟩ := cycle_germ (show (diff X K 0).app x z.val = 0 from z.property)
    obtain ⟨W,hw,i,y,⟨H⟩⟩ := SingularSheaf.contract_inclusion (V := V) (x := x) h hx
    let v := cut (sub (V : Set X)) K 0 u
    let σ : (Sing (space (V : Set X))) _⦋0⦌ := ULift.up (constant (Domain 0) y)
    let c := v (simplex (Sing (space (V : Set X))) σ)
    refine ⟨c,Subtype.ext ?_⟩
    change germ x K 0 (scalar X K c) = z.val
    rw [← he,germ_eq]
    refine ⟨W,W.isOpen,hw,?_⟩
    rw [← cut_sub i u]
    have e : cut (incl i) K 0 v = cut (constant _ y) K 0 v := same_zero_cochain H ⟨v,hv⟩
    rw [e]
    apply simplex_ext (P := Sing (space (W : Set X)))
    intro τ
    exact (cut_apply (sub (W : Set X)) (scalar X K c) τ).trans
      ((scalar_apply c _).trans (cut_apply (constant _ y) v τ).symm)

theorem change_augment (f : Y ⟶ X) (φ : K →+* L) :
    (augment X K).thenMap (changeZ f φ 0) =
      (System.constantMap f.hom.continuous φ.toAddMonoidHom).thenMap (augment Y L) := by
  apply System.Hom.ext
  funext y
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  change germ y L 0 (cochainMap (push f) φ 0 (scalar X K a)) =
    germ y L 0 (scalar Y L (φ a))
  apply congrArg (germ y L 0)
  apply simplex_ext (P := Sing Y)
  intro σ
  change φ (cut f K 0 (scalar X K a) (simplex (Sing Y) σ)) = _
  rw [cut_apply,scalar_apply]
  exact (scalar_apply (φ a) σ).symm

end Co

end Godement

end
end ConjectureE.GeometricCohomology
