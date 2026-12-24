import Transfer.BirationalChow
import Hironaka.Scheme.BlowUpSequence.Basic
import Transfer.BirationalBlowup
import ConjectureE.SymmetricModels.BlowupIntegral
import ConjectureE.BrauerGeometry.BlowUpProjective
import ConjectureE.BrauerGeometry.ResolutionTransport

/-! # Universal Chow isomorphism for sequences of smooth blow-ups -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
open scoped Polynomial
namespace ConjectureE.Transfer.Birational
open GeometricModels.Modification ZeroCycle Family Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k K : Type} [Field k] [Field K]

open Scheme.IdealSheafData
open Scheme.BlowUpSequence

/-- A proper envelope inducing a bijection on zero-cycles modulo rational
equivalence, even after change of base. -/
structure Universal (f : Y ⟶ X) : Prop where
  proper : IsProper f
  lift : Envelope f
  chow : ∀ {L : Type} [Field L] [CharZero L] {U V : Scheme.{0}} {g : U ⟶ V}
    [IsProper g] {i : V ⟶ X} {j : U ⟶ Y} (_ : IsPullback j g f i)
    (p : V ⟶ space L) [IsProper p] (q : U ⟶ space L) [IsProper q] (e : g ≫ p = q),
    Function.Bijective (CH0.push q p g e)

theorem Universal.of_lines {f : Y ⟶ X} [IsProper f] (s : Envelope f) (H : FibreLines f) :
    Universal f := by
  refine ⟨inferInstance,s,?_⟩
  intro L _ _ U V g _ i j sq p _ q _ e
  subst q
  exact (H.change sq).chow p (s.change sq)

theorem Universal.identity : Universal (𝟙 X) :=
  .of_lines (fun _ _ x => ⟨x,Category.comp_id _⟩) (mono_lines _)

theorem push_hom_ext {f g : Y ⟶ X} [IsProper f] [IsProper g]
    {p : X ⟶ space k} [IsProper p] {q : Y ⟶ space k} [IsProper q] (e : f = g)
    {hf : f ≫ p = q} {hg : g ≫ p = q} : CH0.push q p f hf = CH0.push q p g hg := by
  subst g
  rfl

theorem Universal.comp {f : Y ⟶ X} {h : S ⟶ Y} (F : Universal f) (H : Universal h) :
    Universal (h ≫ f) := by
  haveI := F.proper
  haveI := H.proper
  refine ⟨inferInstance,?_,?_⟩
  · intro L _ x
    obtain ⟨y,hy⟩ := F.lift L x
    obtain ⟨z,hz⟩ := H.lift L y
    exact ⟨z,by rw [← Category.assoc,hz,hy]⟩
  intro L _ _ U V g _ i j sq p _ q _ e
  let a := pullback.lift (j ≫ h) g (by rw [Category.assoc,sq.w] : (j ≫ h) ≫ f = g ≫ i)
  let b := pullback.snd f i
  have he : a ≫ b = g := pullback.lift_snd _ _ _
  have s := IsPullback.of_hasPullback f i
  have t : IsPullback j a h (pullback.fst f i) :=
    IsPullback.of_bot (by rw [he]; exact sq) (pullback.lift_fst _ _ _).symm s
  haveI : IsProper a := MorphismProperty.of_isPullback t inferInstance
  have ea : a ≫ b ≫ p = q := by rw [← Category.assoc,he,e]
  have hb := F.chow s p (b ≫ p) rfl
  have ha := H.chow t (b ≫ p) q ea
  have hfg : ⇑(CH0.push q p g e) =
      (CH0.push (b ≫ p) p b rfl) ∘ (CH0.push q (b ≫ p) a ea) := by
    funext z
    exact (DFunLike.congr_fun (push_hom_ext he.symm) z).trans (CH0.push_comp q (b ≫ p) a ea p b rfl z)
  rw [hfg]
  exact hb.comp ha

theorem blowup_variety [CharZero k] (p : X ⟶ space k) (hp : Variety p)
    (Z : X.IdealSheafData) [Smooth (Z.subschemeι ≫ p)] (z : Z.blowUp) :
    Variety (Z.blowUpπ ≫ p) ∧ Universal Z.blowUpπ := by
  haveI := hp.integral
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  haveI := hp.proper
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  haveI := blowUp.isProper_π Z
  obtain ⟨n,hn⟩ := SmoothDimension.global_dimension p
  haveI := BrauerGeometry.Resolution.nonempty_complement Z z
  haveI := blowUp.isIso_π_restrict_compl_support Z
  let U : X.Opens := Z.support.compl
  refine ⟨⟨smooth_blowUpπ_comp_of_smooth p n Z,
    BrauerGeometry.BlowUp.projective p hp.projective Z, BrauerGeometry.Blowup.geometric p Z ‹_›⟩,
    Universal.of_lines ?_ (blowup_lines p n Z)⟩
  let s := inv (Z.blowUpπ ∣_ U) ≫ (Z.blowUpπ ⁻¹ᵁ U).ι
  have hs : s ≫ Z.blowUpπ = U.ι := by
    dsimp [s]
    rw [Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc]
  exact fun _ _ => lift_field p hp Z.blowUpπ U.ι s hs

/-- Sequences of smooth blow-ups preserve smooth projectivity, geometric
integrality, and the Chow group of zero-cycles after every field extension. -/
theorem smooth_blowUpSequence [CharZero k] (p : X ⟶ space k) (hp : Variety p)
    (B : Scheme.BlowUpSequence X) (H : B.IsSmooth p) (z : B.last) :
    Variety (B.composite ≫ p) ∧ Universal B.composite := by
  induction B with
  | nil X =>
    change Variety (𝟙 X ≫ p) ∧ Universal (𝟙 X)
    rw [Category.id_comp]
    exact ⟨hp,.identity⟩
  | cons X D rest ih =>
    obtain ⟨hd,hrest⟩ := (isSmooth_cons_iff p D rest).mp H
    obtain ⟨hp',hD⟩ := blowup_variety p hp D (rest.composite z)
    obtain ⟨hr,hr'⟩ := ih _ hp' hrest z
    change Variety ((rest.composite ≫ D.blowUpπ) ≫ p) ∧ _
    rw [Category.assoc]
    exact ⟨hr,hD.comp hr'⟩

end
end ConjectureE.Transfer.Birational
