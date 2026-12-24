import ConjectureE.SheafLift.KummerCoordinates

/-! # Change of coefficients on the first three resolution terms -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] inverse_additive inverse_left

variable {X Y : Scheme.{0}} {A B : Ab X} {U T : X.Etale} {V : Y.Etale}
    {n m d : ℕ}

abbrev nextMap (u : A ⟶ B) := mapNext (𝟭 (Ab X)) u
abbrev midMap (u : A ⟶ B) := mapMid (𝟭 (Ab X)) u

theorem step_map (u : A ⟶ B) :
    step A ≫ midMap (nextMap u) = midMap u ≫ step B := by
  have eq : Injective.ι (nextObj A) ≫ midMap (nextMap u) =
      nextMap u ≫ Injective.ι (nextObj B) := mapMid_comm (𝟭 _) _
  have ep : proj A ≫ nextMap u = midMap u ≫ proj B := mapNext_comm (𝟭 _) _
  rw [step,Category.assoc,eq,← Category.assoc,ep,Category.assoc]

def changeCoeff (u : A ⟶ B) (T : X.Etale) : ChainMap A T B T where
  coeff := atTest u T
  zero := atTest (midMap u) T
  first := atTest (midMap (nextMap u)) T
  second := atTest (nextMap (nextMap u)) T
  inc x := congrArg (fun m => atTest m T x) (show Injective.ι A ≫ midMap u =
    u ≫ Injective.ι B from mapMid_comm (𝟭 _) _)
  step_comm x := congrArg (fun m => atTest m T x) (step_map u)
  last_comm x := congrArg (fun m => atTest m T x) (show last A ≫ nextMap (nextMap u) =
    midMap (nextMap u) ≫ last B from mapNext_comm (𝟭 _) _)

theorem change_square_same (u : A ⟶ B) (a : T ⟶ U) :
    (changeCoeff u T).Square (changeCoeff u U) a a :=
  ⟨natural _ _ ,natural _ _ ,natural _ _ ,natural _ _⟩

theorem change_cohom (u : A ⟶ B) (x : global (two A)) :
    cohom B ((changeCoeff u _).second x) = extPost (cohom A x) u := by
  obtain ⟨a,rfl⟩ := (sections _).surjective x
  rw [sections_apply,cohom_value]
  have H := class_map.{0} (𝟭 (Ab X)) u a
  rw [mapExt_id] at H
  exact (cohom_value (a ≫ nextMap (nextMap u))).trans H.symm

def larger (X : Scheme.{0}) (h : n ∣ m) : rootsOfUnity X n ⟶ rootsOfUnity X m :=
  kernel.lift _ (kummerInclusion X n) (by
    obtain ⟨r,rfl⟩ := h
    rw [Preadditive.comp_nsmul,Category.comp_id,Nat.mul_comm,mul_smul]
    exact (congrArg (fun t => r • t) (KummerChart.nsmul_incl X n)).trans (smul_zero _))

theorem larger_inclusion (X : Scheme.{0}) (h : n ∣ m) :
    larger X h ≫ kummerInclusion X m = kummerInclusion X n :=
  kernel.lift_ι _ _ _

theorem larger_at (h : n ∣ m) (x : Sec (rootsOfUnity X n) T) :
    atTest (kummerInclusion X m) T (atTest (larger X h) T x) =
      atTest (kummerInclusion X n) T x :=
  congrArg (fun t => atTest t T x) (larger_inclusion X h)

theorem inverse_larger (p : Y ⟶ X) (h : n ∣ m) :
    (etaleInverseImage p).map (larger X h) ≫ inverseImageRoots p m =
      inverseImageRoots p n ≫ larger Y h := by
  apply (cancel_mono (kummerInclusion Y m)).mp
  rw [Category.assoc,Category.assoc,larger_inclusion,inverseImageRoots_inclusion,
    inverseImageRoots_inclusion,← Category.assoc,← Functor.map_comp,larger_inclusion]

abbrev increase (h : n ∣ m) (x : Sheaf.H.{0} (rootsOfUnity X n) 2) :
    Sheaf.H.{0} (rootsOfUnity X m) 2 := extPost x (larger X h)

theorem increase_comp (h : n ∣ m) (e : m ∣ d) (x : Sheaf.H.{0} (rootsOfUnity X n) 2) :
    increase e (increase h x) = increase (h.trans e) x := by
  have he : larger X h ≫ larger X e = larger X (h.trans e) := by
    apply (cancel_mono (kummerInclusion X d)).mp
    rw [Category.assoc,larger_inclusion,larger_inclusion,larger_inclusion]
  rw [increase,increase,post_post,he]

theorem increase_pull (p : Y ⟶ X) (h : n ∣ m) (x : Sheaf.H.{0} (rootsOfUnity X n) 2) :
    rootsPullback p m 2 (increase h x) = increase h (rootsPullback p n 2 x) := by
  change extPost (extPre _ ((extPost x (larger X h)).mapExactFunctor (etaleInverseImage p))) _ =
    extPost (extPost (extPre _ (x.mapExactFunctor (etaleInverseImage p)))
      (inverseImageRoots p n)) (larger Y h)
  rw [map_post,pre_post,post_post,post_post,inverse_larger]

theorem increase_brauer (h : n ∣ m) (hn : 0 < n) (hm : 0 < m)
    (x : Sheaf.H.{0} (rootsOfUnity X n) 2) :
    kummerBrauer X m hm (increase h x) = kummerBrauer X n hn x := by
  apply Subtype.ext
  change extPost (extPost x (larger X h)) (kummerInclusion X m) = extPost x (kummerInclusion X n)
  rw [post_post,larger_inclusion]

end
end ConjectureE.SheafLift.Third
