import ConjectureE.SheafLift.CyclicObstruction

/-! # The connected components of a prime-order étale torsor -/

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

variable {k : Type} [Field k] {X : Scheme.{0}} {T : X.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)} {i : T ⟶ Brauer.topTest X}

theorem Torsor.reaches (t : Torsor i r) {W : Scheme.{0}} (a : W ⟶ T.left)
    [Etale (a ≫ T.hom)] [Surjective (a ≫ T.hom)] (x : T.left) :
    ∃ (g : G) (w : W), (r g).left (a w) = x := by
  let m := a ≫ T.hom
  haveI : Etale T.hom := T.prop
  let f := pullback.fst m T.hom
  let b := pullback.snd m T.hom
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (b ≫ T.hom) (by infer_instance)
  let s : V ⟶ T := MorphismProperty.Over.homMk (f ≫ a)
    ((Category.assoc ..).trans pullback.condition)
  let l : V ⟶ T := MorphismProperty.Over.homMk b rfl
  obtain ⟨y,hy⟩ := b.surjective x
  obtain ⟨Z,j,z,hz,g,e⟩ := t.trans s l ((Brauer.terminalTest _).hom_ext _ _) y
  refine ⟨g,f (j.left z),?_⟩
  have H := congrArg (fun u => u.left z) e
  exact H.trans ((congrArg b hz).trans hy)

theorem Torsor.separate (t : Torsor i r) (prime : Nat.Prime (Nat.card G))
    {W : Scheme.{0}} [PreconnectedSpace W] (a : W ⟶ T.left)
    [Etale (a ≫ T.hom)] [Surjective (a ≫ T.hom)] (ha : IsClopen (Set.range a))
    (ns : ¬ Function.Surjective a) {g : G} {w : W} (h : (r g).left (a w) ∈ Set.range a) :
    g = 1 := by
  by_contra ng
  have sub : Set.range (a ≫ (r g).left) ⊆ Set.range a :=
    (isPreconnected_range (a ≫ (r g).left).continuous).subset_isClopen ha
      ⟨_,Set.mem_range_self w,h⟩
  haveI : Fact (Nat.Prime (Nat.card G)) := ⟨prime⟩
  haveI : Finite G := Nat.finite_of_card_ne_zero prime.ne_zero
  have hpow (d : ℕ) (u : W) : (r (g ^ d)).left (a u) ∈ Set.range a := by
    induction d with
    | zero =>
      rw [pow_zero,t.id]
      exact Set.mem_range_self u
    | succ d ih =>
      rw [pow_succ,t.mul]
      obtain ⟨v,hv⟩ := ih
      change (r g).left ((r (g ^ d)).left (a u)) ∈ Set.range a
      rw [← hv]
      exact sub (Set.mem_range_self v)
  apply ns
  intro x
  obtain ⟨l,u,rfl⟩ := t.reaches a x
  obtain ⟨d,hd⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr
    (show l ∈ Subgroup.zpowers g by rw [zpowers_eq_top_of_prime_card rfl ng]; trivial)
  exact hd ▸ hpow d u

theorem Torsor.mono_component (t : Torsor i r) (prime : Nat.Prime (Nat.card G))
    {W : Scheme.{0}} [PreconnectedSpace W] (a : W ⟶ T.left) [Mono a]
    [Etale (a ≫ T.hom)] [IsFinite (a ≫ T.hom)] [Surjective (a ≫ T.hom)] (ha : IsClopen (Set.range a))
    (ns : ¬ Function.Surjective a) : Mono (a ≫ T.hom) := by
  let m := a ≫ T.hom
  let d := pullback.diagonal m
  let f := pullback.fst m m
  let g := pullback.snd m m
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (f ≫ m) (by infer_instance)
  let s : V ⟶ T := MorphismProperty.Over.homMk (f ≫ a) (Category.assoc ..)
  let l : V ⟶ T := MorphismProperty.Over.homMk (g ≫ a)
    ((Category.assoc ..).trans pullback.condition.symm)
  haveI : Surjective d := by
    constructor
    intro x
    obtain ⟨Z,j,z,hz,b,hb⟩ := t.trans s l ((Brauer.terminalTest _).hom_ext _ _) x
    have H : (r b).left (a (f (j.left z))) = a (g (j.left z)) := congrArg (fun u => u.left z) hb
    have e : b = 1 := t.separate prime a ha ns ⟨_,H.symm⟩
    rw [e,t.id,Category.comp_id] at hb
    have he : j.left ≫ f = j.left ≫ g := by
      apply (cancel_mono a).mp
      rw [Category.assoc,Category.assoc]
      exact congrArg (fun u => u.left) hb
    have hd : (j.left ≫ f) ≫ d = j.left := by
      apply pullback.hom_ext <;>
        simp only [Category.assoc,d,pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id]
      · rfl
      · exact he
    exact ⟨(j.left ≫ f) z,(congrArg (fun u => u z) hd).trans hz⟩
  haveI := Flat.isIso_of_surjective_of_mono d
  have fg : f = g := (cancel_epi d).mp
    ((pullback.diagonal_fst m).trans (pullback.diagonal_snd m).symm)
  exact ⟨fun x y h => (pullback.lift_fst x y h).symm.trans
    ((congrArg (fun u => pullback.lift x y h ≫ u) fg).trans (pullback.lift_snd x y h))⟩

theorem Torsor.integral_or_section (t : Torsor i r) (prime : Nat.Prime (Nat.card G))
    [ConnectedSpace X] (p : X ⟶ space k) [Smooth p] [QuasiCompact p] [IsFinite T.hom] :
    IsIntegral T.left ∨ ∃ a : X ⟶ T.left, a ≫ T.hom = 𝟙 _ := by
  haveI : Etale T.hom := T.prop
  haveI : Surjective T.hom := by
    have h := t.surj
    rw [(Brauer.terminalTest _).hom_ext i (toTop T)] at h
    exact h
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨y,_⟩ := T.hom.surjective x
  obtain ⟨W,_,hW,hc⟩ := EtaleScheme.integral_neighbourhood (T.hom ≫ p)
    (T.left.fromSpecResidueField y)
  by_cases hs : Function.Surjective W.ι
  · haveI : Surjective W.ι := ⟨hs⟩
    haveI := Flat.isIso_of_surjective_of_mono W.ι
    exact Or.inl (IsIntegral.of_isIso W.ι)
  right
  let b := W.ι ≫ T.hom
  have h : IsClopen (Set.range W.ι) := ⟨W.ι.isClosedMap.isClosed_range,W.ι.isOpenMap.isOpen_range⟩
  have hb : IsClopen (Set.range b) := ⟨b.isClosedMap.isClosed_range,b.isOpenMap.isOpen_range⟩
  haveI : PreconnectedSpace ((Functor.fromPUnit X).obj T.right) := inferInstanceAs (PreconnectedSpace X)
  haveI : Surjective b := ⟨Set.range_eq_univ.mp (hb.eq_univ (Set.range_nonempty b))⟩
  haveI := t.mono_component prime W.ι h hs
  haveI := Flat.isIso_of_surjective_of_mono b
  exact ⟨inv b ≫ W.ι,(Category.assoc ..).trans (IsIso.inv_hom_id b)⟩

end
end ConjectureE.SheafLift
