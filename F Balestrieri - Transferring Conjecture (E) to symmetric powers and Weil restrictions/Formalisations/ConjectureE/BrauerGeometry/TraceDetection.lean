import ConjectureE.BrauerGeometry.TraceEvaluation
import ConjectureE.BrauerGeometry.TraceResidue
import ConjectureE.BrauerGeometry.TraceDescent

/-! # Detection of a constant obstruction pair by an ordered arc -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

namespace TwoStep

open IsLocalRing
variable (D : TwoStep k)

local notation "sτ" => spec D.outer.τ.toAlgHom.toRingHom
local notation "sυ" => spec D.υ.toAlgHom.toRingHom

attribute [local instance] inverse_additive inverse_left
variable [CharZero k] {U : X.Etale} {δ γ : U ⟶ U} {s : U.left ⟶ space k}
  {p : Y ⟶ space k} {a b d : Additive kˣ}

theorem detect (hp : Variety p) (u : Brauer.Br Y) (o : X ⟶ Y)
    (e : U.hom ≫ o ≫ p = s)
    (z : integers X ⟶ two (multiplicativeGroup X))
    (hz : classOf.{0} z = (brauerPullback o u).val)
    (h : PairDefect (multiplicativeGroup X) δ γ (value z U)
      (constantUnit U s a) (constantUnit U s b) (constantUnit U s d))
    (v : space D.outer.E ⟶ U.left) (hv : v ≫ s = spec (algebraMap k D.outer.E))
    (hδ : v ≫ δ.left = sτ ≫ v) (hγ : v ≫ γ.left = sυ ≫ v)
    (h₀ : brauerPullback U.hom (brauerPullback o u) = 0) :
    (∃ t : Additive kˣ, t + t = a) ∧ b = 0 := by
  have H (j : U ⟶ U) (t : space D.outer.E ⟶ space D.outer.E) (h : v ≫ j.left = t ≫ v) :
      t ≫ v ≫ U.hom = v ≫ U.hom := by rw [← Category.assoc,← h,Category.assoc,MorphismProperty.Over.w]
  obtain ⟨F,_,_,_,σ,ρ,hσ,hρ,x,hx,he⟩ := D.split_descent hp u o (v ≫ U.hom)
    (by rw [Category.assoc,e,hv]) (H _ _ hδ) (H _ _ hγ)
    (by rw [brauerPullback_comp,AddMonoidHom.comp_apply,brauerPullback_comp,
      AddMonoidHom.comp_apply]; exact (congrArg (brauerPullback v) h₀).trans (map_zero _))
  have hs : σ.toRingHom = D.outer.τ.toAlgHom.toRingHom := RingHom.ext hσ
  have hr : ρ.toRingHom = D.υ.toAlgHom.toRingHom := RingHom.ext hρ
  have hh := pair_specialization x v hx.symm hv σ ρ (by rw [hs,hδ]) (by rw [hr,hγ]) h
  have zk : classOf.{0} (representative x z) = 0 := by
    rw [← pull_class,hz]
    rw [brauerPullback_comp] at he
    exact congrArg Subtype.val he
  obtain ⟨r,t,ha,hd,hb⟩ := field_obstructions hh
    (by intro y;rw [hσ,hσ];exact DFunLike.congr_fun D.outer_involution y)
    (by intro y;rw [hρ,hρ];exact DFunLike.congr_fun D.inner_involution y)
    (by intro y;rw [hσ,hρ,hρ,hσ];exact DFunLike.congr_fun D.commute.eq y) zk
  rw [hσ] at ha
  rw [hρ] at hd
  rw [hρ,hσ] at hb
  obtain ⟨⟨w,hw⟩,hb⟩ := D.norm_test a.toMul b.toMul d.toMul r t ha hd hb
  exact ⟨⟨Additive.ofMul w,congrArg Additive.ofMul hw⟩,congrArg Additive.ofMul hb⟩

end TwoStep

end
end ConjectureE.BrauerGeometry.Trace
