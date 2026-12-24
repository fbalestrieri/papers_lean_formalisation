import Transfer.RelativeSplit
import ConjectureEGeometry.SeveriBrauerProduct

/-! # Splitting the entire relative norm as a finite product

The cartesian square remembers the evaluations on every factor. We
will use it over the line for flat descent and over a geometric point
for the multiplicities of its fibre.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveWeil
open WeilAffine ZeroCycles WeilEvaluation
open scoped TensorProduct
noncomputable section

namespace ConjectureE.Transfer.Weil.Relative

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {Z D Y T S U : Scheme.{0}}

open AuxiliaryProduct
variable {n : ℕ}

section Product
variable (f : Z ⟶ Y) (u : Fin n → (T ⟶ Y))

abbrev parts (i : Fin n) : Over T := Over.mk (pullback.snd f (u i))

abbrev total := product (parts f u)

def leg (i : Fin n) : (total f u).left ⟶ Z :=
  (AuxiliaryProduct.projection (parts f u) i).left ≫ pullback.fst f (u i)

@[reassoc] theorem leg_over (i : Fin n) : leg f u i ≫ f = (total f u).hom ≫ u i := by
  rw [leg,Category.assoc,pullback.condition,← Category.assoc]
  exact congrArg (· ≫ u i) (Over.w (AuxiliaryProduct.projection (parts f u) i))

theorem total_ext (x y : S ⟶ (total f u).left)
    (h : x ≫ (total f u).hom = y ≫ (total f u).hom)
    (he : ∀ i, x ≫ leg f u i = y ≫ leg f u i) : x = y := by
  let l : Over.mk (x ≫ (total f u).hom) ⟶ total f u := Over.homMk x rfl
  let r : Over.mk (x ≫ (total f u).hom) ⟶ total f u := Over.homMk y h.symm
  have H : l = r := by
    apply AuxiliaryProduct.hom_ext
    intro i
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (Category.assoc ..).trans ((he i).trans (Category.assoc ..).symm)
    exact (Over.w (l ≫ AuxiliaryProduct.projection (parts f u) i)).trans
      (Over.w (r ≫ AuxiliaryProduct.projection (parts f u) i)).symm
  exact congrArg Over.Hom.left H

theorem total_lift (b : S ⟶ T) (v : Fin n → (S ⟶ Z))
    (h : ∀ i, v i ≫ f = b ≫ u i) :
    ∃ l : S ⟶ (total f u).left, l ≫ (total f u).hom = b ∧ ∀ i, l ≫ leg f u i = v i := by
  let w (i) : Over.mk b ⟶ parts f u i :=
    Over.homMk (pullback.lift (v i) b (h i)) (pullback.lift_snd ..)
  let l := AuxiliaryProduct.lift (parts f u) w
  refine ⟨l.left,Over.w l,fun i => ?_⟩
  have hw := congrArg Over.Hom.left (lift_projection (parts f u) w i)
  rw [Over.comp_left] at hw
  rw [leg,← Category.assoc,hw]
  exact pullback.lift_fst ..

theorem total_property (P : MorphismProperty Scheme.{0}) [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] (hf : P f) :
    P (total f u).hom :=
  property_product P (parts f u) (fun _ => P.pullback_snd _ _ hf)

end Product

variable {Ω J : Type} [Field Ω] [Algebra k Ω] (e : Ω ⊗[k] K ≃ₐ[Ω] (J → Ω))
    {d : D ⟶ Spec (.of k)} {f : Z ⟶ scalarExtension K d} (M : Model d f)
    (t : T ⟶ Spec (.of Ω)) (a : T ⟶ D) (ha : a ≫ d = t ≫ scalarMap (k := k) Ω)

variable (α : Fin n ≃ J) [Finite J]

abbrev components (i : Fin n) := branch e t a ha (α i)

local notation "c" => components e t a ha α
local notation "Q" => total f c

/-- Scalar extension over any scheme admitting the chosen splitting. -/
theorem product_square :
    ∃ (x : (Q).left ⟶ M.obj) (h : IsPullback x (Q).hom M.r a), ∀ i : Fin n,
      branch e ((Q).hom ≫ t) x (d := M.r ≫ d)
        (by rw [← Category.assoc,h.w,Category.assoc,ha,Category.assoc]) (α i) ≫ M.ev =
        leg f c i := by
  let w (j) := leg f c (α.symm j)
  have he : ((Q).hom ≫ a) ≫ d = ((Q).hom ≫ t) ≫ scalarMap (k := k) Ω := by
    rw [Category.assoc,ha,Category.assoc]
  have hw (j) : w j ≫ f = branch e ((Q).hom ≫ t) ((Q).hom ≫ a) he j := by
    rw [← branch_precomp e t a ha (Q).hom j]
    unfold w
    rw [leg_over]
    simp only [components,Equiv.apply_symm_apply]
  obtain ⟨x,hx,hxe⟩ := split_lift e M _ _ he w hw
  have hx' : x ≫ M.r ≫ d = ((Q).hom ≫ t) ≫ scalarMap (k := k) Ω := by
    rw [← Category.assoc,hx,he]
  have fac (i : Fin n) : branch e ((Q).hom ≫ t) x hx' (α i) ≫ M.ev = leg f c i := by
    simpa only [w,Equiv.symm_apply_apply] using hxe (α i)
  refine ⟨x,IsPullback.mk' hx ?_ ?_,fac⟩
  · intro S u v ux uq
    apply total_ext f c u v uq
    intro i
    rw [← fac,← Category.assoc,← Category.assoc]
    apply congrArg (· ≫ M.ev)
    rw [branch_precomp,branch_precomp]
    apply branch_unique
    · exact (branch_projection ..).trans ux
    exact (branch_structure ..).trans (by rw [← Category.assoc u,← Category.assoc v,
      uq])
  intro S y z h
  have hz : (z ≫ a) ≫ d = (z ≫ t) ≫ scalarMap (k := k) Ω := by rw [Category.assoc,ha,Category.assoc]
  have hy : y ≫ M.r ≫ d = (z ≫ t) ≫ scalarMap (k := k) Ω := by rw [← Category.assoc,h,hz]
  let v (i) := branch e (z ≫ t) y hy (α i) ≫ M.ev
  have h' (i) : v i ≫ f = z ≫ c i := by
    unfold v components
    rw [Category.assoc,branch_precomp]
    exact branch_over e M _ _ hz y h (α i)
  obtain ⟨l,hl,hl'⟩ := total_lift f c z v h'
  refine ⟨l,?_,hl⟩
  have el : (l ≫ x) ≫ M.r = z ≫ a := by rw [Category.assoc,hx,← Category.assoc,hl]
  apply split_ext e M _ _ hz _ _ el h
  intro j
  obtain ⟨i,rfl⟩ := α.surjective j
  have H := hl' i
  rw [← fac,← Category.assoc] at H
  refine Eq.trans ?_ H
  apply congrArg (· ≫ M.ev)
  symm
  apply branch_unique
  · rw [Category.assoc,branch_projection]
  rw [Category.assoc,branch_structure,← Category.assoc l _ (rho e (α i)),
    ← Category.assoc l (Q).hom,hl]

end ConjectureE.Transfer.Weil.Relative
