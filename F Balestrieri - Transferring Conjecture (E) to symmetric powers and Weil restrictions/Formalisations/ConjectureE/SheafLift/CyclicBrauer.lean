import ConjectureE.SheafLift.CyclicFactors
import ConjectureE.SheafLift.RootSections

/-! # Cyclic Brauer classes on a scheme and evaluation on a split fibre -/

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

namespace Cyclic
variable {n : ℕ} [NeZero n] {X : Scheme.{0}} {A : Ab X} {T : X.Etale}
    {r : Label n → (T ⟶ T)} {i : T ⟶ Brauer.topTest X}

omit [NeZero n] in
theorem scale {z : Sec (two A) T} {c : Label n → Label n → Sec A T}
    (d : HasDefect A r z c) (m : ℕ) :
    HasDefect A r (m • z) (fun g h => m • c g h) := by
  obtain ⟨y,b,hy,hb,e⟩ := d
  refine ⟨m • y,fun g => m • b g,by rw [map_nsmul,hy],fun g => ?_,fun g h => ?_⟩
  · rw [map_nsmul,hb,smul_sub,map_nsmul]
  rw [map_nsmul,e,smul_sub,smul_add,map_nsmul]

theorem realize (t : Torsor i r) (u : Sec A T) (hu : ∀ g, res A (r g) u = u) :
    ∃ a : integers X ⟶ two A, n • classOf.{0} a = 0 ∧
      HasDefect A r (value a T) (fun g h => carry g h • u) := by
  obtain ⟨x,hx⟩ := t.realize_defect (A := A) (fun g h => carry g h • u) (by
    intro g h l
    rw [map_nsmul,hu,← add_smul,← add_smul,carry_assoc])
  have H : Lifts A (n • x) := by
    apply t.lift
    rw [map_nsmul]
    apply (scale hx n).kill (fun g => digit g • u)
    intro g h
    rw [map_nsmul,hu,← add_smul,← carry_eq,add_smul,sub_eq_iff_eq_add,
      add_comm,mul_smul]
  obtain ⟨a,rfl⟩ := (sections _).surjective x
  rw [sections_apply,res_value] at hx
  refine ⟨a,?_,hx⟩
  replace H := cohom_vanish.mpr H
  rw [show cohom A (n • (sections _ a)) = n • cohom A (sections _ a) from
    map_nsmul (cohomMap A) _ _,sections_apply,cohom_value] at H
  exact H

omit [NeZero n] in
theorem reindex {G : Type} [Group G] {z : Sec (two A) T}
    {c : Label n → Label n → Sec A T} (d : HasDefect A r z c) (e : G →* Label n) :
    HasDefect A (fun g => r (e g)) z (fun g h => c (e g) (e h)) := by
  obtain ⟨y,b,hy,hb,hc⟩ := d
  exact ⟨y,fun g => b (e g),hy,fun g => hb _,fun g h => by dsimp only; rw [map_mul,hc]⟩

variable {k K : Type} [Field k] [Field K]
    {a : integers X ⟶ two (multiplicativeGroup X)}

/-- Any point which lifts through the torsor annihilates the class. -/
theorem split (x : space k ⟶ X) (j : space k ⟶ T.left) (hj : j ≫ T.hom = x)
    (l : Lifts (multiplicativeGroup X) (value a T)) :
    cohomologicalPullback x 2 (classOf.{0} a) = 0 := by
  rw [pull_class,← cohom_value,cohom_vanish]
  have e : j ≫ T.hom = (Brauer.topTest (space k)).hom ≫ x := hj.trans (Category.id_comp _).symm
  obtain ⟨y,hy⟩ := l
  let m := mapNext (etaleInverseImage x) (inverseImageUnits x)
  refine ⟨pull (U := T) (V := Brauer.topTest _) x (mapMid (etaleInverseImage x) m) j e y,?_⟩
  rw [← pull_map x _ (mapNext (etaleInverseImage x) m) _ _ (mapNext_comm _ m),hy,pull_value]

def constant (p : X ⟶ space k) (T : X.Etale) (q : kˣ) : Sec (multiplicativeGroup X) T :=
  unitSection X T (Units.map (scalar (T.hom ≫ p)).toMonoidHom q)

theorem constant_res (p : X ⟶ space k) (q : kˣ) (j : T ⟶ T) :
    res (multiplicativeGroup X) j (constant p T q) = constant p T q := by
  unfold constant
  refine (map_unitSection j _).trans (congrArg (unitSection X T) (Units.ext ?_))
  apply scalar_natural (T.hom ≫ p) (T.hom ≫ p) j.left (RingHom.id k)
  rw [← Category.assoc,MorphismProperty.Over.w]
  rw [show spec (RingHom.id k) = 𝟙 _ from Spec.map_id _,Category.comp_id]

attribute [local instance] field_etale inverse_left inverse_additive

variable [Algebra k K] [FiniteDimensional k K] [IsGalois k K]

theorem constant_pull (p : X ⟶ space k) (q : kˣ) (x : space k ⟶ X) (hx : x ≫ p = 𝟙 _)
    (j : space K ⟶ T.left) (hj : j ≫ T.hom = (test k K).hom ≫ x) :
    pull (U := T) (V := test k K) x (inverseImageUnits x) j hj (constant p T q) =
      unit k K (Units.map (algebraMap k K).toMonoidHom q) := by
  rw [constant,pull_units,unit_def]
  apply congrArg (unitSection _ _)
  apply Units.ext
  have E := scalar_natural (T.hom ≫ p) (𝟙 (space K)) j (algebraMap k K)
    (by rw [← Category.assoc,hj,Category.assoc,hx]; exact (Category.comp_id (spec (algebraMap k K))).trans (Category.id_comp _).symm) q.val
  unfold scalar at E
  rw [Scheme.Hom.id_appTop,Category.comp_id] at E
  exact E

omit [NeZero n] in
theorem evaluated (p : X ⟶ space k) (q : kˣ) (x : space k ⟶ X) (hx : x ≫ p = 𝟙 _)
    (j : space K ⟶ T.left) (hj : j ≫ T.hom = (test k K).hom ≫ x)
    (e : Gal(K/k) ≃* Label n)
    (he : ∀ g, j ≫ (r (e g)).left = (onField k K g).left ≫ j)
    (d : HasDefect (multiplicativeGroup X) r (value a T)
      (fun g h => carry g h • constant p T q)) :
    FieldDefect (cohomologicalPullback x 2 (classOf.{0} a))
      (fun g h => (Units.map (algebraMap k K).toMonoidHom q) ^ carry (e g) (e h)) := by
  rw [pull_class]
  refine ⟨_,cohom_value (representative x a),?_⟩
  rw [res_value]
  have h := (reindex d e.toMonoidHom).atPoint x (inverseImageUnits x) j hj (onField k K) he
  have E (m : ℕ) (u : Kˣ) : unit k K (u ^ m) = m • unit k K u :=
    map_nsmul (onUnits k K) m (Additive.ofMul u)
  simp_rw [map_nsmul,constant_pull p q x hx j hj] at h
  simp_rw [E]
  exact h

theorem pointed_injective (p : X ⟶ space k) (x : space k ⟶ X) (hx : x ≫ p = 𝟙 _)
    {b c : Brauer X} (hb : brauerPullback x b = 0) (hc : brauerPullback x c = 0)
    (eq : modConstants p b = modConstants p c) : b = c := by
  obtain ⟨a,ha⟩ : ∃ a : Brauer (space k), brauerPullback p a = b - c :=
    QuotientAddGroup.eq_iff_sub_mem.mp eq
  have H := congrArg (brauerPullback x) ha
  rw [← AddMonoidHom.comp_apply,← brauerPullback_comp,hx,brauerPullback_id,
    AddMonoidHom.id_apply,map_sub,hb,hc,sub_zero] at H
  rw [H,map_zero] at ha
  exact sub_eq_zero.mp ha.symm

/-- Two rational points at which a cyclic torsor splits and remains
connected, respectively, force an infinite Brauer quotient. -/
theorem infinite_quotient [NumberField k] [NumberField K]
    (p : X ⟶ space k) (hn : 1 < n) (t : Torsor i r)
    (y : space k ⟶ T.left) (hy : y ≫ T.hom ≫ p = 𝟙 _)
    (x : space k ⟶ X) (hx : x ≫ p = 𝟙 _)
    (j : space K ⟶ T.left) (hj : j ≫ T.hom = (test k K).hom ≫ x)
    (e : Gal(K/k) ≃* Label n)
    (he : ∀ g, j ≫ (r (e g)).left = (onField k K g).left ≫ j) :
    Infinite (ModuloConstants p) := by
  have H (q : Nat.Primes) : ∃ b : Brauer X, brauerPullback (y ≫ T.hom) b = 0 ∧
      ∃ u : Kˣ, u.val = q.val ∧ FieldDefect (brauerPullback x b).val
        (fun g l => u ^ carry (e g) (e l)) := by
    let d : kˣ := Units.mk0 _ (Nat.cast_ne_zero.mpr q.property.ne_zero)
    obtain ⟨a,ha,hd⟩ := realize t (constant p T d) (fun _ => constant_res p d _)
    have ht := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,NeZero.pos n,ha⟩
    refine ⟨⟨_,(AddCommGroup.mem_torsion _ _).mpr ht⟩,Subtype.ext ?_,
      Units.map (algebraMap k K).toMonoidHom d,map_natCast (algebraMap k K) q.val,
      evaluated p d x hx j hj e he hd⟩
    obtain ⟨u,_,hu,_⟩ := hd
    exact split _ y rfl (a := a) ⟨u,hu⟩
  choose b hz hb using H
  refine infinite_defects e hn (fun q => modConstants p (b q))
    (fun q => (brauerPullback x (b q)).val) hb ?_
  intro q q' eq
  dsimp only
  rw [pointed_injective p (y ≫ T.hom) (by rwa [Category.assoc]) (hz q) (hz q') eq]

end Cyclic

end
end ConjectureE.SheafLift
