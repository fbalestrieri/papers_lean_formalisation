import ConjectureE.SheafLift.TestDefects

/-! # The Brauer class of a section over a field test -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] inverse_additive inverse_left
variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E]

attribute [local instance] separable_etale
variable [Algebra k K] [FiniteDimensional k K] [Algebra k E] [FiniteDimensional k E]
    [Algebra K E] [IsScalarTower k K E]

theorem push_defect {X Y : Scheme.{0}} {A : Ab X} {B : Ab Y}
    {U : X.Etale} {V : Y.Etale} {G : Type} [Group G]
    {r : G → (U ⟶ U)} {s : G → (V ⟶ V)}
    {x : Sec (two A) U} {c : G → G → Sec A U}
    (h : HasDefect A r x c) (u : ChainMap A U B V)
    (hu : ∀ g, u.Square u (r g) (s g)) :
    HasDefect B s (u.second x) (fun g j => u.coeff (c g j)) := by
  obtain ⟨y,b,hy,hb,he⟩ := h
  refine ⟨u.first y,fun g => u.zero (b g),?_,fun g => ?_,fun g l => ?_⟩
  · rw [← u.last_comm,hy]
  · rw [← u.step_comm,hb,map_sub,(hu g).first]
  · rw [← u.inc,he,map_sub,map_add,(hu g).zero]

abbrev atBase (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
    [FiniteDimensional k K] : ChainMap (gm k) (test k K) (gm K) (Brauer.topTest (space K)) :=
  ChainMap.fromPull (spec (algebraMap k K)) (inverseImageUnits _) (𝟙 _) rfl

def fieldClass (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
    [FiniteDimensional k K] : Classes k K →+ FieldH2 K :=
  (cohomMap _).comp (atBase k K).second

attribute [local instance] field_etale

variable [FiniteDimensional K E] [IsGalois K E]

omit [FiniteDimensional k K] in
theorem affine_comm :
    spec (RingHom.id E) ≫ (test k E).hom = (test K E).hom ≫ spec (algebraMap k K) := by
  change _ ≫ spec (algebraMap k E) = spec (algebraMap K E) ≫ _
  rw [spec_comp,spec_comp,RingHom.id_comp,← IsScalarTower.algebraMap_eq]

abbrev atExtension (k K E : Type) [Field k] [CharZero k] [Field K] [Field E]
    [Algebra k K] [Algebra k E] [FiniteDimensional k E] [Algebra K E] [IsScalarTower k K E]
    [FiniteDimensional K E] [IsGalois K E] :
    ChainMap (gm k) (test k E) (gm K) (test K E) :=
  ChainMap.fromPull (spec (algebraMap k K)) (inverseImageUnits _) (spec (RingHom.id E)) affine_comm

variable {x : Classes k K} {c : Gal(E/K) → Gal(E/K) → Eˣ}

theorem extension_square :
    (atExtension k K E).Square (atBase k K) (downTo k K E) (overTop K E) := by
  apply ChainMap.square
  change spec (RingHom.id E) ≫ spec (algebraMap K E) = spec (algebraMap K E) ≫ 𝟙 _
  rw [show spec (RingHom.id E) = 𝟙 _ from Spec.map_id _,Category.id_comp,Category.comp_id]

omit [FiniteDimensional k K] in
theorem extension_action (g : Gal(E/K)) :
    (atExtension k K E).Square (atExtension k K E) (act k g) (onField K E g) := by
  apply ChainMap.square
  change spec (RingHom.id E) ≫ spec g.toAlgHom.toRingHom = spec g.toAlgHom.toRingHom ≫ spec (RingHom.id E)
  rw [show spec (RingHom.id E) = 𝟙 _ from Spec.map_id _,Category.id_comp,Category.comp_id]

omit [FiniteDimensional k K] in
theorem extension_unit (u : Eˣ) : (atExtension k K E).coeff (unit k E u) = unit K E u :=
  (pull_unit (algebraMap k K) (RingHom.id E) affine_comm u).trans
    (congrArg (unit K E) (Units.ext rfl))

theorem Describes.field (h : Describes x c) :
    FieldDefect (fieldClass k K x) c := by
  refine ⟨(atBase k K).second x,rfl,?_⟩
  have H := push_defect h (atExtension k K E) extension_action
  simp_rw [extension_square.second,extension_unit] at H
  exact H

theorem fieldClass_zero (x : Classes k K) : fieldClass k K x = 0 ↔ Lifts (gm k) x := by
  obtain ⟨E,_,_,_,_,_,_,_,c,h⟩ := describes_exists x
  exact h.field.zero_iff.trans h.lifts.symm

theorem fieldClass_surj : Function.Surjective (fieldClass k K) := by
  intro b
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨E,c,hc⟩ := field_defect_exists b (AlgebraicClosure K)
  haveI : FiniteDimensional k E := Module.Finite.trans K _
  obtain ⟨x,hx⟩ := realize_defect (k := k) hc.cocycle
  exact ⟨x,hx.field.unique hc⟩

def br (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
    [FiniteDimensional k K] : Classes k K →+ Brauer (space K) :=
  (fieldClass k K).codRestrict _ (fun x => by
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    exact field_torsion _)

theorem br_zero (x : Classes k K) : br k K x = 0 ↔ Lifts (gm k) x :=
  (show br k K x = 0 ↔ fieldClass k K x = 0 from
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩).trans (fieldClass_zero _)

theorem br_surj : Function.Surjective (br k K) := by
  intro b
  obtain ⟨x,hx⟩ := fieldClass_surj (k := k) b.val
  exact ⟨x,Subtype.ext hx⟩

end
end ConjectureE.SheafLift.Third
