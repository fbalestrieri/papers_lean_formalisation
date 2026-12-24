import ConjectureE.ComparisonTheory.ComparisonRoots

/-! # The Kummer sheaf as analytic zero-cycles -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace Comparison

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement

variable {K L M : Type} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]

variable (p : X ⟶ Spec CField)

open ConjectureE.SheafLift.Boundary LowDegree RootTrace

local notation "μ" => KummerSequence.rootsOfUnity
variable (n : ℕ) [NeZero n]

variable [Smooth p]

def zeroValue (s : Sec (cycles p (ZMod n) 0) U) (x : Pt (U.hom ≫ p)) : ZMod n :=
  (identify p (ZMod n) 0 U s).val x

omit [NeZero n] in
theorem zeroValue_res (a : V ⟶ U) (s : Sec (cycles p (ZMod n) 0) U)
    (x : Pt (V.hom ≫ p)) :
    zeroValue p n (res _ a s) x = zeroValue p n s (Kummer.change p a x) := by
  rw [zeroValue,identify_res]
  rfl

omit [NeZero n] in
theorem zeroValue_ext {s t : Sec (cycles p (ZMod n) 0) U}
    (h : ∀ x, zeroValue p n s x = zeroValue p n t x) : s = t :=
  (identify p (ZMod n) 0 U).injective (Subtype.ext (funext h))

def zeroAt (U : X.Etale) : Sec (μ X n) U →+ Sec (cycles p (ZMod n) 0) U :=
  (identify p (ZMod n) 0 U).symm.toAddMonoidHom.comp
    (AddMonoidHom.mk' (fun s => ⟨fun x => rootValue p n (U := U) x s,rootValue_regular p n s⟩)
      (fun a b => Subtype.ext (funext fun x => map_add (rootValue p n (U := U) x) a b)))

theorem zeroAt_apply (s : Sec (μ X n) U) (x : Pt (U.hom ≫ p)) :
    zeroValue p n (zeroAt p n U s) x = rootValue p n x s := by
  rw [zeroValue,zeroAt,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply]
  rfl

def rootsToZero : μ X n ⟶ cycles p (ZMod n) 0 where
  hom :=
    { app := fun V => AddCommGrpCat.ofHom (zeroAt p n V.unop)
      naturality := by
        intro V W a
        apply AddCommGrpCat.ext
        intro s
        apply zeroValue_ext p n
        intro x
        change zeroValue p n (zeroAt p n W.unop (res _ a.unop s)) x =
          zeroValue p n (res _ a.unop (zeroAt p n V.unop s)) x
        rw [zeroAt_apply,rootValue_res,zeroValue_res,zeroAt_apply] }

theorem rootsToZero_apply (s : Sec (μ X n) U) (x : Pt (U.hom ≫ p)) :
    zeroValue p n (atTest (rootsToZero p n) U s) x = rootValue p n x s :=
  zeroAt_apply p n s x

instance rootsToZero_mono : Mono (rootsToZero p n) := by
  apply sec_mono
  intro U s t he
  apply eq_locally
  intro x
  obtain ⟨V,a,_,_,w,hw⟩ := Kummer.integral_test p U x
  haveI := V.prop
  haveI : Nonempty ↥((𝟭 Scheme).obj V.left) := ⟨w⟩
  obtain ⟨y,hy,_⟩ := point_in (V.hom ≫ p) isOpen_univ.isLocallyClosed Set.univ_nonempty
  have H := congrArg (fun u => zeroValue p n u (Kummer.change p a ⟨y,hy⟩)) he
  dsimp only at H
  rw [rootsToZero_apply,rootsToZero_apply,← rootValue_res,← rootValue_res] at H
  refine ⟨V,a,w,hw,?_⟩
  obtain ⟨g,hg⟩ := labels_surjective p (primitive n) V (res _ a s)
  obtain ⟨l,hl⟩ := labels_surjective p (primitive n) V (res _ a t)
  rw [← hg,← hl,rootValue_label,rootValue_label] at H
  rw [← hg,← hl,H]

instance rootsToZero_epi : Epi (rootsToZero p n) := by
  apply epi_of_local
  intro U s x
  obtain ⟨V,a,_,_,hx⟩ := Kummer.integral_test p U x
  haveI := V.prop
  haveI : PathConnectedSpace (Pt (V.hom ≫ p)) :=
    Connected.path_connected (X := V.left) (V.hom ≫ p)
  have hc : IsLocallyConstant (zeroValue p n (res _ a s)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr (identify p (ZMod n) 0 V (res _ a s)).property
  obtain ⟨y⟩ := (inferInstance : Nonempty (Pt (V.hom ≫ p)))
  refine ⟨V,a,hx,labels p (primitive n) V (zeroValue p n (res _ a s) y),zeroValue_ext p n ?_⟩
  intro z
  rw [rootsToZero_apply,rootValue_label]
  exact hc.apply_eq_of_preconnectedSpace y z

instance rootsToZero_iso : IsIso (rootsToZero p n) := isIso_of_mono_of_epi _

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
