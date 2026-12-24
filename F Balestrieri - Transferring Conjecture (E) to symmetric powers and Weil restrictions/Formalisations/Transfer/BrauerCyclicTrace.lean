import Transfer.BrauerDetection
import ConjectureE.SheafLift.CyclicBrauer

/-! # Evaluation of cyclic classes at closed points -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.CyclicDetection
open SheafLift SheafLift.Cyclic Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] field_etale inverse_left inverse_additive

variable {k E F B : Type} [Field k] [Field E] [Field F] [Field B]
  [Algebra F B] [FiniteDimensional F B] [IsGalois F B]
  {I : Type} [Fintype I] {X Y : Scheme.{0}} {n : ℕ} {T : X.Etale}
  {r : Label n → (T ⟶ T)}

/-- Evaluation with an arbitrary splitting field and character. -/
theorem evaluated (p : X ⟶ space E) (q : Eˣ) (x : space F ⟶ X)
    (j : space B ⟶ T.left) (hj : j ≫ T.hom = (test F B).hom ≫ x)
    (ι : E →+* B) (hι : j ≫ T.hom ≫ p = spec ι)
    (χ : Gal(B/F) →* Label n)
    (he : ∀ g, j ≫ (r (χ g)).left = (onField F B g).left ≫ j)
    {a : integers X ⟶ two (multiplicativeGroup X)}
    (d : HasDefect (multiplicativeGroup X) r (value a T)
      (fun g h => carry g h • constant p T q)) :
    FieldDefect (cohomologicalPullback x 2 (classOf.{0} a))
      (fun g h => (Units.map ι.toMonoidHom q) ^ carry (χ g) (χ h)) := by
  have hh : pull (U := T) (V := test F B) x (inverseImageUnits x) j hj (constant p T q) =
      unit F B (Units.map ι.toMonoidHom q) := by
    rw [constant,pull_units,unit_def]
    apply congrArg (unitSection _ _)
    apply Units.ext
    have H := scalar_natural (T.hom ≫ p) (𝟙 (space B)) j ι (by rw [hι,Category.id_comp]) q.val
    unfold scalar at H
    rw [Scheme.Hom.id_appTop,Category.comp_id] at H
    exact H
  rw [pull_class]
  refine ⟨_,cohom_value (representative x a),?_⟩
  rw [res_value]
  have h := (reindex d χ).atPoint x (inverseImageUnits x) j hj (onField F B) he
  have H (m : ℕ) (u : Bˣ) : unit F B (u ^ m) = m • unit F B u :=
    map_nsmul (onUnits F B) m (Additive.ofMul u)
  simp_rw [map_nsmul,hh] at h
  simp_rw [H]
  exact h

omit [Fintype I] in
theorem sum_defect (S : Finset I) (b : I → FieldH2 F)
    (c : I → Gal(B/F) → Gal(B/F) → Bˣ)
    (h : ∀ i, FieldDefect (b i) (c i)) :
    FieldDefect (∑ i ∈ S, b i) (fun g t => ∏ i ∈ S, c i g t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.prod_empty]
    refine ⟨0,map_zero (cohomMap _),0,fun _ => 0,?_,fun g => ?_,fun g l => ?_⟩
    · rw [map_zero,map_zero]
    · rw [map_zero,map_zero,sub_zero]
    dsimp only
    rw [unit_one,map_zero,map_zero,add_zero,sub_zero]
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j).mul ih

/-- Two points over the same extension see the same value of every
constant. Hence a difference of values factors through the quotient. -/
def difference_map (p : X ⟶ space k) (x y : space F ⟶ X) (h : x ≫ p = y ≫ p) :
    ModuloConstants p →+ Brauer (space F) :=
  QuotientAddGroup.lift (Brauer.Br₀ p) (brauerPullback x - brauerPullback y) (by
    rintro _ ⟨a,rfl⟩
    rw [AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,← AddMonoidHom.comp_apply,
      ← brauerPullback_comp,h,brauerPullback_comp,AddMonoidHom.comp_apply,sub_self])

variable [NumberField E] [NumberField B]

/-- Data of the fibres of an étale cyclic torsor at a point and
its conjugates, over one common splitting field. -/
structure Fibres (p : X ⟶ space E) (r : Label n → (T ⟶ T))
    (ι : I → E →ₐ[ℚ] B) (χ : I → Gal(B/F) →* Label n)
    (x : space F ⟶ Y) (tr : Brauer X →+ Brauer Y) where
  points : I → (space F ⟶ X)
  lifts : I → (space B ⟶ T.left)
  overPoint : ∀ i, lifts i ≫ T.hom = (test F B).hom ≫ points i
  scalar : ∀ i, lifts i ≫ T.hom ≫ p = spec (ι i).toRingHom
  act : ∀ i g, lifts i ≫ (r (χ i g)).left = (onField F B g).left ≫ lifts i
  transfer : ∀ a, brauerPullback x (tr a) = ∑ i, brauerPullback (points i) a

theorem Fibres.defect {p : X ⟶ space E}
    {ι : I → E →ₐ[ℚ] B} {χ : I → Gal(B/F) →* Label n}
    {x : space F ⟶ Y} {tr : Brauer X →+ Brauer Y}
    (f : Fibres p r ι χ x tr) (q : Eˣ)
    {a : integers X ⟶ two (multiplicativeGroup X)}
    (d : HasDefect (multiplicativeGroup X) r (value a T)
      (fun g h => carry g h • constant p T q))
    {h : classOf.{0} a ∈ AddCommGroup.torsion _} :
    FieldDefect (brauerPullback x (tr ⟨classOf.{0} a,h⟩)).val (factor ι χ q) := by
  rw [f.transfer]
  let w : Brauer X := ⟨classOf.{0} a,h⟩
  have e : (∑ i, brauerPullback (f.points i) w).val =
      ∑ i, (brauerPullback (f.points i) w).val :=
    map_sum (AddCommGroup.torsion (FieldH2 F)).subtype _ _
  rw [e]
  exact sum_defect Finset.univ _ _ (fun i =>
    evaluated p q _ (f.lifts i) (f.overPoint i) _ (f.scalar i) (χ i) (f.act i) d)

end
end ConjectureE.Transfer.CyclicDetection
