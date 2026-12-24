import ConjectureE.SymmetricModels.AbelianCharacters

/-! # A connected component of a pulled back finite étale cover -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

structure Sheet (a : U ⟶ Y) (f : T ⟶ Y) where
  S : Scheme.{0}
  [integral : IsIntegral S]
  t : S ⟶ T
  g : S ⟶ U
  comm : t ≫ f = g ≫ a
  [openMap : IsOpenImmersion (pullback.lift t g comm)]
  [closed : IsClosedImmersion (pullback.lift t g comm)]

namespace Sheet

attribute [instance] integral openMap closed
variable {a : U ⟶ Y} {f : T ⟶ Y} (C : Sheet a f)

abbrev inc := pullback.lift C.t C.g C.comm

theorem inc_fst : C.inc ≫ pullback.fst f a = C.t := pullback.lift_fst ..
theorem inc_snd : C.inc ≫ pullback.snd f a = C.g := pullback.lift_snd ..

instance [IsFinite f] : IsFinite C.g := by
  rw [← C.inc_snd]
  infer_instance

instance [Etale f] : Etale C.g := by
  rw [← C.inc_snd]
  infer_instance

instance [Etale a] : Etale C.t := by
  rw [← C.inc_fst]
  infer_instance

theorem ext {m n : P ⟶ C.S} (ht : m ≫ C.t = n ≫ C.t)
    (hg : m ≫ C.g = n ≫ C.g) : m = n := by
  apply (cancel_mono C.inc).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,C.inc_fst,ht]
  rw [Category.assoc,Category.assoc,C.inc_snd,hg]

theorem exists_sheet [Nonempty U] (p : U ⟶ space k) [Smooth p] [QuasiCompact p] (a : U ⟶ Y)
    (f : T ⟶ Y) [IsFinite f] [Etale f] [Surjective f] : Nonempty (Sheet a f) := by
  obtain ⟨z,-⟩ := (pullback.snd f a).surjective (Classical.arbitrary U)
  obtain ⟨O,-,hi,hc⟩ := EtaleScheme.integral_neighbourhood (pullback.snd f a ≫ p)
    ((pullback f a).fromSpecResidueField z)
  have e : (O.ι ≫ pullback.fst f a) ≫ f = (O.ι ≫ pullback.snd f a) ≫ a := by
    rw [Category.assoc,Category.assoc,pullback.condition]
  have he : pullback.lift _ _ e = O.ι := by
    apply pullback.hom_ext <;> simp
  exact ⟨{ S := O, integral := hi, t := O.ι ≫ pullback.fst f a, g := O.ι ≫ pullback.snd f a,
           comm := e, openMap := by rw [he]; infer_instance
           closed := by rw [he]; infer_instance }⟩

theorem permute (r : U ⟶ U) (hr : r ≫ a = a) (m n : space K ⟶ C.S)
    (ht : m ≫ C.t = n ≫ C.t) (hg : m ≫ C.g ≫ r = n ≫ C.g) :
    ∃ b : C.S ⟶ C.S, b ≫ C.t = C.t ∧ b ≫ C.g = C.g ≫ r := by
  let v := pullback.lift C.t (C.g ≫ r)
    (show C.t ≫ f = (C.g ≫ r) ≫ a by rw [Category.assoc,hr,C.comm])
  have hv : v ≫ pullback.fst f a = C.t := pullback.lift_fst ..
  have hw : v ≫ pullback.snd f a = C.g ≫ r := pullback.lift_snd ..
  have e : m ≫ v = n ≫ C.inc := by
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,hv,C.inc_fst,ht]
    rw [Category.assoc,Category.assoc,hw,C.inc_snd,hg]
  have hc : IsClopen (Set.range C.inc) :=
    ⟨C.inc.isClosedMap.isClosed_range,C.inc.isOpenMap.isOpen_range⟩
  let x := IsLocalRing.closedPoint K
  have H : Set.range v ⊆ Set.range C.inc := (isPreconnected_range v.continuous).subset_isClopen hc
    ⟨v (m x),Set.mem_range_self _,n x,congrArg (fun l : space K ⟶ pullback f a => l x) e.symm⟩
  let b := IsOpenImmersion.lift C.inc v H
  have hb : b ≫ C.inc = v := IsOpenImmersion.lift_fac ..
  refine ⟨b,?_,?_⟩
  · rw [← C.inc_fst,← Category.assoc,hb,hv,C.inc_fst]
  rw [← C.inc_snd,← Category.assoc,hb,hw,C.inc_snd]

end Sheet

theorem normalize_map (u : S ⟶ P) [QuasiCompact u] [QuasiSeparated u]
    (b : S ⟶ S) (r : P ⟶ P) [IsIso r] (hr : b ≫ u = u ≫ r) :
    ∃ B : u.normalization ⟶ u.normalization,
      u.toNormalization ≫ B = b ≫ u.toNormalization ∧
        B ≫ u.fromNormalization = u.fromNormalization ≫ r := by
  let v := b ≫ u.toNormalization
  let w := u.fromNormalization ≫ inv r
  have he : u = v ≫ w := by
    unfold v w
    rw [Category.assoc,← Category.assoc u.toNormalization,
      Scheme.Hom.toNormalization_fromNormalization,← Category.assoc,hr,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id]
  refine ⟨u.normalizationDesc v w he,u.toNormalization_normalizationDesc _ _ _,?_⟩
  apply (cancel_mono (inv r)).mp
  rw [Category.assoc,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  exact u.normalizationDesc_comp v w he

end
end ConjectureE.Symmetric
