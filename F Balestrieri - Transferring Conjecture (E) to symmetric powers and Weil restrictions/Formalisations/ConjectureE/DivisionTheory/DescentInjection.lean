import ConjectureE.DivisionTheory.DescentTrivial

/-! # Injectivity on first cohomology under extension of algebraically closed fields -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory
open SheafLift Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ space k} {i : Y ⟶ X}
    {E F : Level k} {n : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
open SheafLift.Spread SheafLift.Spread.Link SheafLift.RootTrace
attribute [local instance] inverse_additive inverse_left
variable {Ω : Type} [Field Ω] {S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω}
    {η : space Ω ⟶ S} {U : X.Etale} {D : Y.Etale} {a : Link i D U}
variable {U₁ : X.Etale} {D₁ : Y.Etale} {b : Link i D₁ U₁}
    {s t : U₁ ⟶ U} {f g : D₁ ⟶ D}

theorem written_zero [IsAffine S] [Flat p] [Surjective U.hom] [IsAffine U.left]
    [Surjective (pair s t).left] {x : global (nextObj (μ X n))} {d : Sec (μ X n) U₁}
    (h : IsPullback i q p η) (ha : a.Cartesian) (hb : b.Cartesian)
    (hs : Rel b a s f) (ht : Rel b a t g) (hn : 0 < n) (H : Written s t x d)
    (he : rootsPullback i n 1 (first (Brauer.topTest X) n x) = 0) :
    ∃ F : Stage η, rootsPullback (lower p F) n 1 (first (Brauer.topTest X) n x) = 0 := by
  obtain ⟨c,hc⟩ := (H.move hs ht).coboundary ((first_global i x).trans he)
  obtain ⟨F,z,hz⟩ := a.coefficient h ha hn c
  haveI := change_cover (lower p F) U
  haveI := change_pair (lower p F) s t
  refine ⟨F,?_⟩
  rw [← first_global]
  apply (H.move (rel_canonical (lower p F) s) (rel_canonical (lower p F) t)).vanish z
  apply (b.extend h F).coeff_injective (liftPoint_cart h F) (extend_cart hb h F) n
  have e : chain (canonical (lower p F) U₁) (b.extend h F) (liftPoint_fst h F) = b :=
    link_ext (extend_map ..)
  rw [← chain_coeff _ _ (liftPoint_fst h F),e,hc,map_sub,
    ((hs.extend h F).square n).coeff,((ht.extend h F).square n).coeff,hz]

theorem spread_zero [IsAffine S] [Flat p] [QuasiCompact p] (h : IsPullback i q p η)
    (hn : 0 < n) (x : H X n 1) (he : rootsPullback i n 1 x = 0) :
    ∃ F : Stage η, rootsPullback (lower p F) n 1 x = 0 := by
  haveI := QuasiCompact.compactSpace_of_compactSpace p
  haveI : CompactSpace (Brauer.topTest X).left := inferInstanceAs (CompactSpace X)
  obtain ⟨z,rfl⟩ := first_onto (Brauer.topTest X) n x
  obtain ⟨U,l,v,hU,_,hs,hv⟩ := sheafEpi_singleAffineCover (proj (μ X n)) z
  haveI : Surjective U.hom := by
    have e : l = toTop U := (Brauer.terminalTest _).hom_ext _ _
    rw [e] at hs
    exact hs
  haveI := standard_pairs U
  have h' : atTest (proj (μ X n)) _ v = onTest z U := by
    rw [show l = toTop U from (Brauer.terminalTest _).hom_ext _ _] at hv
    exact hv
  obtain ⟨d,hd⟩ := written (left U) (right U) z v h'
  exact written_zero h (canonical_cart i U) (pairs_cart (canonical_cart i U))
    (canonical i U).pairs_left (canonical i U).pairs_right hn hd he

theorem injective_one [IsAlgClosed k]
    {p : X ⟶ space k} {η : space Ω ⟶ space k} [QuasiCompact p]
    (h : IsPullback i q p η) (hn : 0 < n) :
    Function.Injective (rootsPullback i n 1) := by
  intro x y he
  obtain ⟨F,hF⟩ := spread_zero h hn (x-y) (by rw [map_sub,he,sub_self])
  obtain ⟨t,ht⟩ := Spread.rational F.down
  let a := pullback.lift (𝟙 X) (p ≫ t) (show 𝟙 X ≫ p = (p ≫ t) ≫ F.down by
    rw [Category.id_comp,Category.assoc,ht,Category.comp_id])
  have ha : a ≫ lower p F = 𝟙 X := pullback.lift_fst ..
  have e := congrArg (rootsPullback a n 1) hF
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,ha,rootsPullback_id,map_zero] at e
  exact sub_eq_zero.mp e

end
end ConjectureE.DivisionTheory
