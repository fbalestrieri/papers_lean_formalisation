import ConjectureE.BrauerGeometry.TraceGeneration

/-! # The incidence trace on the ordered open -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.SymmetricTrace
open Infinitesimal SheafLift SheafLift.RootTrace
open BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {k L ι : Type} [Field k] [Field L] {X V T U Y Z : Scheme.{0}}
    {p : X ⟶ space k} {s : T ⟶ space k} {π : ι → (T ⟶ X)}
    {n m d : ℕ}

open BrauerGeometry.Trace Adelic Brauer
variable {v : V ⟶ space k} {q : Y ⟶ space k} {E : FlatDiagram q p} {o : V ⟶ Y}
    (D : Symmetric.Ordered p v (Fin m))

/-- The arithmetic Brauer trace becomes the sum of the ordered pullbacks
on the configuration open. -/
theorem ordered_trace [CharZero k] (h : D.Transfer E o) (b : Br X) :
    brauerPullback (D.q ≫ o) (E.trace b) =
      brauerPullback D.j (∑ i, brauerPullback (D.π i) b) := by
  obtain ⟨l,hl,ht⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (Brauer.torsion b)
  obtain ⟨a,ha⟩ := kummer_lift_of_charZero X l p hl b ht
  have he : kummerBrauer X l hl a = b := Subtype.ext ha
  obtain ⟨u,hu,hu'⟩ := h l hl a
  rw [← he,← hu,kummerBrauer_natural,hu',map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← kummerBrauer_natural,brauerPullback_comp,AddMonoidHom.comp_apply]

/-- Equality of the trace with a constant on the marked resolution implies
the corresponding equality on the whole power. -/
theorem ordered_constant [NumberField k] [Nonempty (Fin m)] [Nonempty V]
    (hp : Variety p) (h : D.Transfer E o) (ho : o ≫ q = v) (b : Br X) (c : FieldBr k)
    (hc : brauerPullback q c = E.trace b) :
    ∑ i, brauerPullback (D.π i) b = brauerPullback D.b c := by
  have hP := ordered_variety D.product hp ((Nat.zero_le _).trans_lt (Classical.arbitrary (Fin m)).isLt)
  haveI := hP.integral D.b
  haveI := hP.smooth
  haveI : Nonempty D.U := D.q.surjective.nonempty
  apply open_brauer_injective D.b D.j
  rw [← ordered_trace D h,← hc,← AddMonoidHom.comp_apply,← brauerPullback_comp,
    Category.assoc,ho,D.over,brauerPullback_comp,AddMonoidHom.comp_apply]

section One
variable (A : Symmetric.Ordered p v (Fin 1))

/-- For a singleton tuple the point is already ordered. -/
theorem one_quotient : IsIso A.q := by
  let d := pullback.diagonal A.q
  haveI : Surjective d := by
    constructor
    intro z
    let x := (pullback A.q A.q).fromSpecResidueField z
    let f := pullback.fst A.q A.q
    let g := pullback.snd A.q A.q
    have e : (x ≫ f) ≫ A.q = (x ≫ g) ≫ A.q := by
      rw [Category.assoc,Category.assoc,pullback.condition]
    obtain ⟨σ,hσ⟩ := (A.fibre _ _).mp e
    have hfg : x ≫ f = x ≫ g := by
      apply A.ext
      · rw [← A.over,← Category.assoc,← Category.assoc,e]
      intro i
      simpa only [Subsingleton.elim (σ i) i] using (hσ i).symm
    have hd : (x ≫ f) ≫ d = x := by
      apply pullback.hom_ext <;>
        simp only [Category.assoc,d,pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id]
      · rfl
      exact hfg
    let t := IsLocalRing.closedPoint ((pullback A.q A.q).residueField z)
    exact ⟨(x ≫ f) t,(congrArg (fun u => u t) hd).trans (Scheme.fromSpecResidueField_apply _ _)⟩
  haveI : IsIso d := (isIso_iff_isOpenImmersion_and_surjective d).mpr ⟨inferInstance,inferInstance⟩
  haveI : Mono A.q := (pullback.isIso_diagonal_iff A.q).mp inferInstance
  exact Flat.isIso_of_surjective_of_mono A.q

/-- The ordered open in the first power is all of X. -/
theorem one_projection : IsIso (A.j ≫ A.π 0) := by
  haveI : Surjective A.j := by
    constructor
    intro z
    let x := A.P.fromSpecResidueField z
    have h := (A.distinct _ x).mpr (fun _ _ _ => Subsingleton.elim _ _)
    exact h ⟨IsLocalRing.closedPoint _,Scheme.fromSpecResidueField_apply _ _⟩
  haveI := (isIso_iff_isOpenImmersion_and_surjective A.j).mpr ⟨inferInstance,inferInstance⟩
  let f := A.product.lift p (fun _ => 𝟙 X) (fun _ => Category.id_comp _)
  have hf (i) : f ≫ A.π i = 𝟙 _ := A.product.lift_proj ..
  haveI : IsIso (A.π 0) := by
    refine ⟨f,A.product.ext ?_ ?_,hf _⟩
    · rw [Category.assoc,show f ≫ A.b = p from A.product.lift_over ..,A.product.over,Category.id_comp]
    intro i
    rw [Category.assoc,hf,Category.comp_id,Category.id_comp,Subsingleton.elim i (0 : Fin 1)]
  infer_instance

/-- For m = 1 generation follows by transporting the class along the
isomorphism on the configuration open. -/
theorem one_generates [NumberField k] (hq : Variety q) [IsOpenImmersion o]
    (h : A.Transfer E o) [Nonempty V] : E.Generates := by
  haveI := hq.integral q
  haveI := hq.smooth
  haveI := one_quotient A
  haveI := one_projection A
  haveI : Nonempty A.U := A.q.surjective.nonempty
  let f := inv (A.j ≫ A.π 0) ≫ A.q ≫ o
  have hf : (A.j ≫ A.π 0) ≫ f = A.q ≫ o := IsIso.hom_inv_id_assoc ..
  intro c
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (Br₀ q) c
  refine ⟨brauerPullback f b,congrArg (modConstants q) (open_brauer_injective q (A.q ≫ o) ?_)⟩
  rw [ordered_trace A h,Fin.sum_univ_one,← AddMonoidHom.comp_apply,← brauerPullback_comp,
    ← AddMonoidHom.comp_apply,← brauerPullback_comp,hf]
end One

/-- Surjectivity follows from ordered Kummer descent in dimension at
least two, with the singleton tuple treated directly. -/
theorem generates [NumberField k] [Nonempty (Fin m)] [Nonempty V]
    (hp : Variety p) [SmoothOfRelativeDimension d p] (hd : 2 ≤ d) (hz : FirstZeros p)
    (hq : Variety q) [IsOpenImmersion o] (ho : o ≫ q = v) (h : D.Transfer E o) :
    E.Generates := by
  by_cases hm : m = 1
  · subst m
    exact one_generates D hq h
  have hm' : 0 < m := (Nat.zero_le _).trans_lt (Classical.arbitrary (Fin m)).isLt
  haveI : Nontrivial (Fin m) := ⟨⟨⟨0,hm'⟩,⟨1,by omega⟩,
    fun eq => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val eq)⟩⟩
  exact Configuration.generates D hp hd hz hq o ho inferInstance _ h

end
end ConjectureE.Transfer.SymmetricTrace
