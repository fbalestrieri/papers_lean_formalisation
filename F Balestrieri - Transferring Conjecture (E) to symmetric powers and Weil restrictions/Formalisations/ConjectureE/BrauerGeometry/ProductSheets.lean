import ConjectureE.SymmetricModels.Ordered
import ConjectureE.SheafLift.KummerDegree
import ConjectureE.SheafLift.KummerCoproduct

/-! # A finite étale family with as many distinct sections as its degree splits -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Symmetric
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Infinitesimal SheafLift SheafLift.RootTrace
variable {k L : Type} [Field k] [Field L] {X V U T Y Z S : Scheme.{0}} {n m : ℕ}

theorem algebra_section {A : Type} [CommRing A] [Algebra L A]
    (x : space L ⟶ space A) (hx : x ≫ Disc.base L A = 𝟙 _) :
    ∃ a : A →ₐ[L] L, spec a.toRingHom = x := by
  let f := (Spec.preimage x).hom
  have he : spec f = x := Spec.map_preimage _
  have hh : f.comp (algebraMap L A) = RingHom.id L := by
    have e : CommRingCat.ofHom (f.comp (algebraMap L A)) = 𝟙 (CommRingCat.of L) := by
      apply Spec.map_injective
      rw [CommRingCat.ofHom_comp,Spec.map_comp]
      change spec f ≫ Disc.base L A = Spec.map (𝟙 _)
      rw [he,hx,Spec.map_id]
    exact congrArg CommRingCat.Hom.hom e
  exact ⟨{ f with commutes' := fun c => DFunLike.congr_fun hh c },he⟩

namespace Sheets

variable (f : X ⟶ Y) [IsFinite f] [Etale f] (j : Fin m → (Y ⟶ X))
    (h : ∀ i, j i ≫ f = 𝟙 _) (hr : ∀ y, f.finrank y = m)
    (hi : ∀ {L : Type} [Field L] (y : space L ⟶ Y), Function.Injective fun i => y ≫ j i)

include h hr hi in
theorem full (x : space L ⟶ X) : ∃ i, (x ≫ f) ≫ j i = x := by
  classical
  let y := x ≫ f
  let C := Disc.FiniteChart.ofFinite f y
  have he : Module.finrank L C.ring = m := (Disc.FiniteChart.field_rank
    (F := L) (A := C.ring) C.sq).trans (hr _)
  let u := C.sq.lift x (𝟙 _) (Category.id_comp y).symm
  let v (i : Fin m) := C.sq.lift (y ≫ j i) (𝟙 _)
    (by rw [Category.assoc,h,Category.comp_id,Category.id_comp])
  obtain ⟨a,ha⟩ := algebra_section (A := C.ring) (L := L) u (C.sq.lift_snd ..)
  choose b hb using fun i => algebra_section (A := C.ring) (L := L) (v i) (C.sq.lift_snd ..)
  have hv (i) : spec (b i).toRingHom ≫ C.lift = y ≫ j i := by
    rw [hb]
    exact C.sq.lift_fst ..
  have inj : Function.Injective b := by
    intro i l e
    apply hi y
    dsimp only
    rw [← hv,← hv,e]
  letI : Fintype (C.ring →ₐ[L] L) := Fintype.ofFinite _
  have ec : Fintype.card (Fin m) = Fintype.card (C.ring →ₐ[L] L) := by
    apply le_antisymm (Fintype.card_le_of_injective _ inj)
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,← he]
    exact card_algHom_le_finrank ..
  obtain ⟨i,rfl⟩ := (Fintype.bijective_iff_injective_and_card b).mpr ⟨inj,ec⟩ |>.2 a
  refine ⟨i,?_⟩
  change y ≫ j i = _
  rw [← hv,ha]
  exact C.sq.lift_fst ..

omit [IsFinite f] in
include h in
theorem section_open (i : Fin m) : IsOpenImmersion (j i) := by
  haveI : IsIso (j i ≫ f) := by rw [h]; infer_instance
  haveI := Etale.of_comp (j i) f
  haveI := mono_of_mono_fac (h i)
  exact IsOpenImmersion.of_flat_of_mono _

omit [IsFinite f] in
include h in
theorem factor (i : Fin m) (x : space L ⟶ X) (t : space L) (hx : x t ∈ Set.range (j i)) :
    (x ≫ f) ≫ j i = x := by
  haveI := section_open f j h i
  have he : Set.range x ⊆ Set.range (j i) := by
    rintro _ ⟨z,rfl⟩
    rwa [Subsingleton.elim z t]
  let a := IsOpenImmersion.lift _ _ he
  have ha : a ≫ j i = x := IsOpenImmersion.lift_fac ..
  rw [← ha,Category.assoc a (j i) f,h,Category.comp_id]

include h hr hi in
theorem split : Nonempty (IsColimit (Cofan.mk X j)) := by
  haveI : ∀ i, IsOpenImmersion (j i) := section_open f j h
  apply nonempty_isColimit_cofanMk_of
  · apply top_unique
    intro x _
    let u := X.fromSpecResidueField x
    let t := IsLocalRing.closedPoint (X.residueField x)
    obtain ⟨i,hi⟩ := full f j h hr hi u
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨i,(u ≫ f) t,?_⟩
    change ((u ≫ f) ≫ j i) t = x
    rw [hi]
    exact X.fromSpecResidueField_apply x t
  intro i l hil
  apply disjoint_iff_inf_le.mpr
  rintro x ⟨hx,hx'⟩
  let u := X.fromSpecResidueField x
  let t := IsLocalRing.closedPoint (X.residueField x)
  have he : u t = x := X.fromSpecResidueField_apply x t
  refine (hil (hi (u ≫ f) ?_)).elim
  exact (factor f j h i u t ((congrArg (· ∈ Set.range (j i)) he).mpr hx)).trans
    (factor f j h l u t ((congrArg (· ∈ Set.range (j l)) he).mpr hx')).symm

include h hr hi in
theorem trace {r : ℕ} (a : H X n r) :
    tr f n r a = ∑ i, rootsPullback (j i) n r a := by
  haveI : ∀ i, IsIso (j i ≫ f) := by
    intro i
    rw [h]
    infer_instance
  rw [RootTrace.coproduct f j (split f j h hr hi).some]
  apply Finset.sum_congr rfl
  intro i _
  rw [RootTrace.congr _ _ _ (h i),iso_tr,IsIso.inv_id,rootsPullback_id,
    AddMonoidHom.id_apply]

end Sheets

end
end ConjectureE.Symmetric
