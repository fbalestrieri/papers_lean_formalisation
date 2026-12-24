import ConjectureE.ProjectiveSpace.ProjectiveCriterion

/-! # A locally directed refinement of an atlas

An index includes a choice of trivialization. The preorder remembers
only inclusion of the chart domains. The refinement lets us glue
Cartesian families using mathlib's relative gluing theorem.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {k I S : Type} [Field k] [SemilatticeInf S]
    {p : X ⟶ Spec (.of k)} {D : ChartRings S} (A : Atlas p D) (L : Equations D I)

namespace Equations

structure Triv where
  U : S
  idx : I
  le : U ≤ L.U idx

instance : Preorder L.Triv := Preorder.lift Triv.U

def full (i : I) : L.Triv := ⟨L.U i,i,le_rfl⟩

abbrev Triv.R {L : Equations D I} (V : L.Triv) := D.ring V.U

variable {L}

def Triv.restrict {V W : L.Triv} (e : V ≤ W) : W.R →+* V.R :=
  D.res (show V.U ≤ W.U from e)

theorem Triv.restrict_id (V : L.Triv) : Triv.restrict (le_refl V) = RingHom.id _ :=
  D.res_id _

theorem Triv.restrict_comp {U V W : L.Triv} (e : U ≤ V) (f : V ≤ W) :
    (Triv.restrict e).comp (Triv.restrict f) = Triv.restrict (e.trans f) :=
  D.res_comp (show U.U ≤ V.U from e) (show V.U ≤ W.U from f)

end Equations

namespace Atlas
open Equations

variable (h : A.Covers L)

def refined (h : A.Covers L) : X.OpenCover where
  I₀ := L.Triv
  X V := Spec V.R
  f V := A.inc V.U
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_,fun V => A.isOpen V.U⟩
    obtain ⟨i,hi⟩ := h x
    exact ⟨L.full i,hi⟩

instance : Preorder (A.refined L h).I₀ := inferInstanceAs (Preorder L.Triv)

theorem restrict_triv {V W : L.Triv} (e : V ≤ W) :
    Spec.map (CommRingCat.ofHom (Triv.restrict e)) ≫ A.inc W.U = A.inc V.U :=
  A.restrict (show V.U ≤ W.U from e)

instance locally_directed : (A.refined L h).LocallyDirected where
  trans {V W} e := Spec.map (CommRingCat.ofHom (Triv.restrict
    (show (V : L.Triv) ≤ W from leOfHom e)))
  trans_id V := by
    rw [← cancel_mono (A.inc (V : L.Triv).U), A.restrict_triv L]
    exact (Category.id_comp _).symm
  trans_comp {U V W} e f := by
    rw [← cancel_mono (A.inc (W : L.Triv).U), Category.assoc, A.restrict_triv L,
      A.restrict_triv L,A.restrict_triv L]
  w {V W} e := A.restrict_triv L (leOfHom e)
  directed {V W} x := by
    change L.Triv at V W
    let T : L.Triv := ⟨V.U ⊓ W.U,V.idx,inf_le_left.trans V.le⟩
    let l := pullback.fst (A.inc V.U) (A.inc W.U)
    let r := pullback.snd (A.inc V.U) (A.inc W.U)
    have hmem : A.inc V.U (l x) ∈ Set.range (A.inc T.U) := by
      apply A.overlap
      exact ⟨⟨_,rfl⟩,⟨r x,congrArg (fun m => m x)
        (show r ≫ A.inc W.U = l ≫ A.inc V.U from pullback.condition.symm)⟩⟩
    obtain ⟨y,hy⟩ := hmem
    refine ⟨T,homOfLE (show T ≤ V from inf_le_left),homOfLE (show T ≤ W from inf_le_right),y,?_⟩
    apply l.isOpenEmbedding.injective
    apply (A.inc V.U).isOpenEmbedding.injective
    dsimp only [l]
    erw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst_assoc,
      A.restrict_triv L]
    exact hy
  property_trans {V W} e := by
    let a := Spec.map (CommRingCat.ofHom (Triv.restrict (show (V : L.Triv) ≤ W from leOfHom e)))
    haveI : IsOpenImmersion (a ≫ A.inc W.U) := by
      rw [A.restrict_triv L]
      infer_instance
    exact IsOpenImmersion.of_comp a (A.inc W.U)

end Atlas
end
end ConjectureE.ProjectiveSpace
