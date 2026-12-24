import ConjectureE.Core.DegreeCriteria
import ConjectureE.Disc.IteratedBaseChange

/-! # Detecting an exceptional place with a prime-order character on point classes -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField
namespace ConjectureE
open ZeroCycle Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 290000
set_option maxRecDepth 3500

namespace CH0
variable {k F E : Type} [Field k] [Field F] [Field E] {X : Scheme.{0}} {l : ℕ}

theorem separate_mod {M : Type*} [AddCommGroup M] (hl : Nat.Prime l) {x y : M}
    (hne : ModN.mkQ l x ≠ ModN.mkQ l y) :
    ∃ χ : M →+ ZMod l, χ x - χ y = 1 := by
  letI : Fact l.Prime := ⟨hl⟩
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one (ZMod l) (sub_ne_zero.mpr hne)
  exact ⟨g.toAddMonoidHom.comp (ModN.mkQ l),by rw [map_sub] at hg; exact hg⟩

structure Distinct (q : X ⟶ space k) [IsProper q] (l : ℕ) where
  x : RationalPoint q
  y : RationalPoint q
  χ : CH0 q →+ ZMod l
  value : χ (RationalPoint.cls q x) - χ (RationalPoint.cls q y) = 1

theorem distinct_after (q : X ⟶ space k) [IsProper q] (hl : Nat.Prime l)
    (h : ¬ConstantNorms q l) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : Module.Finite k E),
      Nonempty (Distinct (structureMap E q) l) := by
  unfold ConstantNorms at h
  push Not at h
  obtain ⟨L,_,_,_,x,y,hx,hy,e⟩ := h
  obtain ⟨χ,hχ⟩ := separate_mod hl e
  let f := χ.comp (transfer q L (normDescends q L))
  let a : RationalPoint (structureMap L q) := ⟨liftPoint q x hx,pullback.lift_snd ..⟩
  let b : RationalPoint (structureMap L q) := ⟨liftPoint q y hy,pullback.lift_snd ..⟩
  refine ⟨L,inferInstance,inferInstance,inferInstance,⟨a,b,f,?_⟩⟩
  change f (upstairs q x hx) - f (upstairs q y hy) = 1
  unfold f
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,transfer_upstairs,transfer_upstairs,hχ]

theorem distinct_direct [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (p : X ⟶ space k) [IsProper p] (h : Distinct (structureMap E (structureMap F p)) l) :
    Nonempty (Distinct (structureMap E p) l) := by
  let e := Disc.direct F E p
  let q := structureMap E (structureMap F p)
  let r := structureMap E p
  have he : e.hom ≫ r = q := Disc.direct_snd F E p
  have hi : e.inv ≫ q = r := by rw [← he,e.inv_hom_id_assoc]
  let χ := h.χ.comp (push r q e.inv hi)
  have hc (z : RationalPoint q) :
      χ (RationalPoint.cls r (RationalPoint.image q r e.hom he z)) = h.χ (RationalPoint.cls q z) := by
    have H : RationalPoint.image r q e.inv hi (RationalPoint.image q r e.hom he z) = z :=
      Subtype.ext (by simp only [RationalPoint.image,Category.assoc,e.hom_inv_id,Category.comp_id])
    rw [show χ = _ from rfl,AddMonoidHom.comp_apply,RationalPoint.push,H]
  exact ⟨RationalPoint.image q r e.hom he h.x,RationalPoint.image q r e.hom he h.y,χ,
    by rw [hc,hc]; exact h.value⟩

theorem distinct_extension (p : X ⟶ space k) [IsProper p] (F : Type) [Field F] [Algebra k F]
    (hl : Nat.Prime l) (h : ¬ConstantNorms (structureMap F p) l) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : Module.Finite F E)
      (_ : Algebra k E) (_ : IsScalarTower k F E), Nonempty (Distinct (structureMap E p) l) := by
  obtain ⟨L,_,_,_,⟨d⟩⟩ := distinct_after _ hl h
  letI : Algebra k L := Algebra.compHom L (algebraMap k F)
  haveI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,distinct_direct p d⟩

end CH0

end
end ConjectureE
