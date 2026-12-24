import Transfer.SymmetricTupleProjection

/-! # Projection on the configuration open and on split tuples -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k : Type} [Field k]
open Symmetric
variable {U V : Scheme.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : X ⟶ space k} {r : Y ⟶ space k} {s : U ⟶ space k} {t : V ⟶ space k}

namespace Tuple
variable (D : Symmetric.Ordered p s ι) (E : Symmetric.Ordered r t ι)
    (v : X ⟶ Y) (hv : v ≫ r = p)

/-- The order on the projected tuple is the order on the original tuple. -/
def Projects (x : S ⟶ D.U) (y : S ⟶ E.U) : Prop :=
  y ≫ E.j ≫ E.b = x ≫ D.j ≫ D.b ∧
  ∀ i, y ≫ E.j ≫ E.π i = x ≫ D.j ≫ D.π i ≫ v

include hv in
theorem lift_order (x : S ⟶ D.U) (h : Preserves D v x) :
    ∃ y : S ⟶ E.U, Projects D E v x y := by
  let y := IsOpenImmersion.lift E.j (x ≫ project D E v hv) ((preserves_iff D E v hv x).mp h)
  have he : y ≫ E.j = x ≫ project D E v hv := IsOpenImmersion.lift_fac ..
  refine ⟨y,?_,fun i => ?_⟩
  · rw [← Category.assoc,he,Category.assoc,project_over]
  rw [← Category.assoc,he,Category.assoc,project_eval]

theorem Projects.pull {x : S ⟶ D.U} {y : S ⟶ E.U} (h : Projects D E v x y) (a : T ⟶ S) :
    Projects D E v (a ≫ x) (a ≫ y) := by
  constructor
  · rw [Category.assoc,Category.assoc,h.1]
  intro i
  rw [Category.assoc,Category.assoc,h.2 i]

section
variable [CharZero k] [Smooth s] [IsSeparated t]

theorem projection :
    ∃ f : (good D E v hv).toScheme ⟶ V,
      f ≫ t = (good D E v hv).ι ≫ s ∧
      ∀ {S : Scheme.{0}} (a : S ⟶ (good D E v hv).toScheme) (x : S ⟶ D.U),
        x ≫ D.q = a ≫ (good D E v hv).ι →
        ∃ y : S ⟶ E.U, y ≫ E.q = a ≫ f ∧ Projects D E v x y := by
  let h := (good D E v hv).ι
  let u := pullback.fst D.q h
  let q := pullback.snd D.q h
  have he : u ≫ D.q = q ≫ h := pullback.condition
  have H := good_preserves D E v hv u (by
    rw [he]
    rintro _ ⟨z,rfl⟩
    exact (q z).property)
  obtain ⟨b,hb⟩ := lift_order D E v hv u H
  obtain ⟨f,hf,hs⟩ := descend_tuples D E v (h ≫ s) q u h he rfl b hb.1 hb.2
  refine ⟨f,hs,?_⟩
  intro S a x ha
  let l := pullback.lift x a ha
  have hl : l ≫ u = x := pullback.lift_fst ..
  have hl' : l ≫ q = a := pullback.lift_snd ..
  refine ⟨l ≫ b,?_,?_⟩
  · rw [Category.assoc,← hf,← Category.assoc,hl']
  have hb' := Projects.pull D E v (x := u) (y := b) hb l
  rw [hl] at hb'
  exact hb'

end

variable (e : Y ⟶ X) (he : e ≫ v = 𝟙 Y) (eh : e ≫ p = r)

include he eh in
theorem section_order :
    ∃ a : E.U ⟶ D.U, Projects E D e (𝟙 _) a ∧ Preserves D v a := by
  have H : Preserves E e (𝟙 E.U) := by
    intro L _ z i j h
    apply E.injective z
    simpa only [Category.id_comp,Category.assoc,he,Category.comp_id] using congrArg (· ≫ v) h
  obtain ⟨a,ha⟩ := lift_order E D e eh (𝟙 E.U) H
  refine ⟨a,ha,?_⟩
  intro L _ z i j h
  apply E.injective z
  have h' (l : ι) : a ≫ D.j ≫ D.π l ≫ v = E.j ≫ E.π l := by
    simpa only [Category.id_comp,Category.assoc,he,Category.comp_id] using congrArg (· ≫ v) (ha.2 l)
  simpa only [h'] using h

variable [CharZero k] [Smooth t] [IsSeparated s]

include he eh in
theorem section_map :
    ∃ (a : V ⟶ (good D E v hv).toScheme) (b : E.U ⟶ D.U),
      a ≫ (good D E v hv).ι ≫ s = t ∧
      b ≫ D.q = E.q ≫ a ≫ (good D E v hv).ι ∧ Projects E D e (𝟙 _) b := by
  obtain ⟨b,hb,hb'⟩ := section_order D E v e he eh
  obtain ⟨g,hg,hgt⟩ := descend_tuples E D e t E.q (𝟙 _) (𝟙 _)
    (by rw [Category.id_comp,Category.comp_id]) (Category.id_comp _) b hb.1 hb.2
  have H : Set.range g ⊆ good D E v hv := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := E.q.surjective x
    apply preserves_good D E v hv b hb'
    rw [← hg]
    exact ⟨z,rfl⟩
  have h : Set.range g ⊆ Set.range (good D E v hv).ι := by rw [Scheme.Opens.range_ι]; exact H
  let a := IsOpenImmersion.lift (good D E v hv).ι g h
  have ha : a ≫ (good D E v hv).ι = g := IsOpenImmersion.lift_fac ..
  refine ⟨a,b,?_,?_,hb⟩
  · rw [← Category.assoc,ha,hgt]
  rw [ha,hg]

variable [Smooth s] [IsSeparated t]

include he eh in
/-- The descended projection is a retraction on the open where the
projected entries are distinct. -/
theorem retraction :
    ∃ (f : (good D E v hv).toScheme ⟶ V) (a : V ⟶ (good D E v hv).toScheme)
      (b : E.U ⟶ D.U), f ≫ t = (good D E v hv).ι ≫ s ∧ a ≫ f = 𝟙 V ∧
        b ≫ D.q = E.q ≫ a ≫ (good D E v hv).ι ∧ Projects E D e (𝟙 _) b := by
  obtain ⟨f,hf,H⟩ := projection D E v hv
  obtain ⟨a,b,_,hb,h⟩ := section_map D E v hv e he eh
  obtain ⟨w,hw,hw'⟩ := H (E.q ≫ a) b (by rw [Category.assoc,hb])
  have hew : w = 𝟙 E.U := by
    apply E.ext
    · exact hw'.1.trans h.1
    intro i
    rw [hw'.2 i]
    simpa only [Category.assoc,he,Category.comp_id] using congrArg (· ≫ v) (h.2 i)
  haveI : Flat E.q := (Etale.iff_flat_and_formallyUnramified.mp inferInstance).1
  refine ⟨f,a,b,hf,(cancel_epi E.q).mp ?_,hb,h⟩
  rw [← Category.assoc,← hw,hew,Category.id_comp,Category.comp_id]

end Tuple

end
end ConjectureE.BrauerGeometry.Trace
