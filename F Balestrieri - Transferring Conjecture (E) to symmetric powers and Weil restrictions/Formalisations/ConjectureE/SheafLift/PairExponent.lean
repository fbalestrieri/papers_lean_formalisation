import ConjectureE.SheafLift.EvaluatedCoordinates

/-! # Each transition is a constant times a power of the coordinate ratio -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Projective
open ProjectiveSpace ConjectureEGeometry.AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

open Divisor
variable {z : Pic.Rep (P k d)} {V W : (P k d).Etale} (D : Frames z)

theorem evaluated_units {ι A : Type} [CommRing A] [Algebra (MvPolynomial ι k) A] (j : ι)
    [IsLocalization.Away (MvPolynomial.X (R := k) j) A] (p : space A ⟶ V.left) [IsIso p]
    (hc : (p ≫ V.hom) ≫ projectiveStructure k d =
      spec ((algebraMap (MvPolynomial ι k) A).comp MvPolynomial.C))
    (v : Γ(V.left,⊤)ˣ) (hv : (unitValue p v).val = algebraMap (MvPolynomial ι k) A (MvPolynomial.X j))
    (u : Γ(V.left,⊤)ˣ) :
    ∃ (a : kˣ) (m : ℤ), u = constUnit V a * v ^ m := by
  obtain ⟨a,m,he⟩ := coordinate_unit j _ hv (unitValue p u)
  have hinj : Function.Injective (unitValue p) :=
    Units.map_injective (ConcreteCategory.bijective_of_isIso (p.appTop ≫ (Scheme.ΓSpecIso _).hom)).1
  refine ⟨a,m,hinj ?_⟩
  rw [map_mul,map_zpow,eval_const p _ hc]
  exact he

theorem pair_units {i : Fin (d+1)} (j : Other i) (u : Γ((pairTest k j).left,⊤)ˣ) :
    ∃ (a : kˣ) (m : ℤ), u = constUnit (pairTest k j) a *
      transUnit (V := pairTest k j) ⟨i,pairLeft k j⟩ ⟨j.val,pairRight k j⟩ ^ m := by
  have hc : (𝟙 (space (localRing k j)) ≫ (pairTest k j).hom) ≫ projectiveStructure k d =
      spec (pairScalar k j) := by
    change (𝟙 _ ≫ pairMap k j) ≫ _ = _
    rw [Category.id_comp,pair_formula,affinePoint_over]
  exact evaluated_units (V := pairTest k j) (A := localRing k j) j (𝟙 _) hc _ (pair_variable k j) u

def Expressed {i j : Fin (d+1)} (a : V ⟶ chart k d i) (b : V ⟶ chart k d j)
    (c : kˣ) (m : ℤ) : Prop :=
  res (mid (G (P k d))) a (D.y i) - res _ b (D.y j) =
    UnitChart.unit V (constUnit V c * transUnit (V := V) ⟨i,a⟩ ⟨j,b⟩ ^ m)

theorem expressed_res {i j : Fin (d+1)} {a : V ⟶ chart k d i} {b : V ⟶ chart k d j}
    {c : kˣ} {m : ℤ} (he : Expressed D a b c m) (l : W ⟶ V) :
    Expressed D (l ≫ a) (l ≫ b) c m := by
  unfold Expressed at *
  have e := congrArg (res (mid (G (P k d))) l) he
  rw [map_sub,res_comp,res_comp,UnitChart.unit_res] at e
  rw [e]
  exact congrArg (UnitChart.unit W) (by
    change unitsOf l.left _ = _ * transUnit (pullTag l ⟨i,a⟩) (pullTag l ⟨j,b⟩) ^ m
    rw [map_mul,map_zpow,trans_res,const_res])

theorem expression (i j : Fin (d+1)) :
    ∃ (c : kˣ) (m : ℤ), ∀ (V : (P k d).Etale) (a : V ⟶ chart k d i)
      (b : V ⟶ chart k d j), Expressed D a b c m := by
  by_cases e : j = i
  · subst j
    refine ⟨1,0,fun V a b => ?_⟩
    rw [Expressed,Pic.frame_mono a b,sub_self,map_one,zpow_zero,mul_one]
    change 0 = atTest (Injective.ι _) V (sectionsUnits V 0)
    rw [map_zero,map_zero]
  let t : Other i := ⟨j,e⟩
  obtain ⟨u,hu⟩ := (D.frame i).transition (D.frame j) (pairLeft k t) (pairRight k t)
  obtain ⟨c,m,hc⟩ := pair_units t u
  rw [hc] at hu
  refine ⟨c,m,fun V a b => ?_⟩
  obtain ⟨l⟩ := to_pair k t a b
  have he := expressed_res D (a := pairLeft k t) (b := pairRight k t)
    (c := c) (m := m) hu.symm l
  rwa [Pic.frame_mono (l ≫ pairLeft k t) a,Pic.frame_mono (l ≫ pairRight k t) b] at he

end
end ConjectureE.SheafLift.Projective
