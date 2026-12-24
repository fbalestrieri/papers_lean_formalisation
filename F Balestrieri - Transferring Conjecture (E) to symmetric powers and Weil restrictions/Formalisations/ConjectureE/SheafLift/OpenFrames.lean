import ConjectureE.SheafLift.AlignedSections

/-! # Open frames for first cohomology of units -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Pic
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

open UnitChart ChowFiniteOrder

theorem embed_div (u v : Γ(U.left,⊤)ˣ) :
    UnitChart.unit U (u/v) = UnitChart.unit U u - UnitChart.unit U v := by
  apply eq_sub_iff_add_eq.mpr
  rw [← UnitChart.unit_mul,div_mul_cancel]

theorem embed_pow (u : Γ(U.left,⊤)ˣ) (n : ℕ) :
    UnitChart.unit U (u^n) = n • UnitChart.unit U u := by
  change atTest (Injective.ι _) U (sectionsUnits U (n • Additive.ofMul u)) = _
  rw [map_nsmul,map_nsmul]

theorem unit_of_equal {a b : Sec (mid (G X)) U}
    (h : atTest (proj (G X)) U a = atTest (proj (G X)) U b) :
    ∃ u, UnitChart.unit U u = a - b := by
  obtain ⟨t,ht⟩ := exact_at (G X) U (a-b) (by rw [map_sub,h,sub_self])
  obtain ⟨v,rfl⟩ := (sectionsUnits _).surjective t
  exact ⟨v.toMul,ht⟩

structure Frame (z : Rep X) where
  test : X.Etale
  isOpen : IsOpenImmersion test.hom
  lift : Sec (mid (G X)) test
  eq : atTest (proj (G X)) test lift = value z test

attribute [instance] Frame.isOpen

namespace Frame

variable {z : Rep X} (A B : Frame z)
abbrev domain : Set X := Set.range A.test.hom

theorem near (z : Rep X) (x : X) : ∃ A : Frame z, x ∈ A.domain := by
  obtain ⟨_,⟨O,hO,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  let T : X.Etale := MorphismProperty.Over.mk ⊤ (Scheme.Opens.ι O) (inferInstance : Etale (Scheme.Opens.ι O))
  haveI : IsAffine T.left := hO
  obtain ⟨V,i,hi,⟨t,ht⟩,u,hu⟩ := Support.first_near (U := T) (value z T) ⟨x,hx⟩
  rw [res_value] at hu
  haveI : IsOpenImmersion T.hom := inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι O))
  haveI : IsOpenImmersion V.hom := by rw [← MorphismProperty.Over.w i]; infer_instance
  refine ⟨⟨V,inferInstance,u,hu⟩,t,?_⟩
  change V.hom t = x
  rw [← MorphismProperty.Over.w i,Scheme.Hom.comp_apply]
  exact congrArg T.hom ht

abbrev here (a : U ⟶ A.test) := res (mid (G X)) a A.lift

theorem here_proj (a : U ⟶ A.test) : atTest (proj (G X)) U (A.here a) = value z U := by
  rw [here,natural,A.eq,res_value]

theorem here_res (a : U ⟶ A.test) (i : V ⟶ U) :
    res (mid (G X)) i (A.here a) = A.here (i ≫ a) := res_comp ..

theorem transition (a : U ⟶ A.test) (b : U ⟶ B.test) :
    ∃ u, UnitChart.unit U u = A.here a - B.here b :=
  unit_of_equal ((A.here_proj a).trans (B.here_proj b).symm)

def change (f : Y ⟶ X) : Frame (inverse f z) where
  test := changed f A.test
  isOpen := inferInstanceAs (IsOpenImmersion (pullback.snd A.test.hom f))
  lift := (cmp f A.test).zero A.lift
  eq := at_proj (U := A.test) (D := changed f A.test) (z := z) f (pullback.fst A.test.hom f)
    pullback.condition A.eq

theorem domain_change (f : Y ⟶ X) : (A.change f).domain = f ⁻¹' A.domain :=
  Scheme.Pullback.range_snd _ _

end Frame

end
end ConjectureE.SheafLift.Pic
