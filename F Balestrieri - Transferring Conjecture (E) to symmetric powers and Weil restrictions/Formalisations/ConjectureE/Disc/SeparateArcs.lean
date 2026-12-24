import ConjectureE.Disc.ArcAvoidance

/-! # Simultaneously separating the branches of an effective cycle -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped PowerSeries
namespace ConjectureE.Disc
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] seriesScalars finite free genericAlgebra genericSeriesScalars genericFieldScalars
  genericFinite genericPushout

theorem distinct_choices {ι W : Type} [Fintype ι] {A : ι → Type}
    (f : ∀ i, A i → W) (h : ∀ i (T : Finset W), ∃ a : A i, f i a ∉ T) :
    ∃ a : ∀ i, A i, Function.Injective fun i => f i (a i) := by
  classical
  suffices ∀ s : Finset ι, ∃ a : ∀ i, A i, Set.InjOn (fun i => f i (a i)) s by
    simpa only [Finset.coe_univ,Set.injOn_univ] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun i => (h i ∅).choose, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := h i (s.image fun j => f j (a j))
    refine ⟨Function.update a i b,?_⟩
    rw [Finset.coe_insert,Set.injOn_insert (show i ∉ (s : Set ι) from hi)]
    have eq (j : ι) (hj : j ∈ s) : Function.update a i b j = a j :=
      Function.update_of_ne (by rintro rfl; exact hi hj) b a
    refine ⟨ha.congr fun j hj => congrArg (f j) (eq j hj).symm,?_⟩
    rintro ⟨j,hj,hij⟩
    dsimp only at hij
    rw [eq j hj,Function.update_self] at hij
    exact hb (Finset.mem_image.mpr ⟨j,hj,hij⟩)

variable {F : Type} [Field F] {X : Scheme.{0}} (p : X ⟶ Spec (.of F))

/-- The residue field with its algebra structure determined by the given structure map. -/
def Residue (_p : X ⟶ Spec (.of F)) (x : ClosedPoint X) : Type := X.residueField x.val

instance residueField (x : ClosedPoint X) : Field (Residue p x) :=
  inferInstanceAs (Field (X.residueField x.val))

instance residueAlgebra (x : ClosedPoint X) : Algebra F (Residue p x) :=
  (residueMap p x.val).toAlgebra

instance residueFinite [LocallyOfFiniteType p] (x : ClosedPoint X) :
    Module.Finite F (Residue p x) := residueMap_finite p x

def embed (x : ClosedPoint X) : Spec (.of (Residue p x)) ⟶ X :=
  X.fromSpecResidueField x.val

instance embedClosed (x : ClosedPoint X) : IsClosedImmersion (embed p x) :=
  isClosed_singleton_iff_isClosedImmersion.mp x.property

theorem embed_over (x : ClosedPoint X) : embed p x ≫ p = base F (Residue p x) :=
  (Spec.map_preimage (X.fromSpecResidueField x.val ≫ p)).symm

abbrev Index (z : ZeroCycle X) := Σ x : ↥z.support, Fin (count z x.val)

variable [LocallyOfFiniteType p] [IsSeparated p] (z : ZeroCycle X)

structure Separation where
  arc : ∀ i : Index z, Arc p (embed p i.1.val)
  inj : Function.Injective fun i => (arc i).genericPoint

theorem separate [CharZero F] [Smooth p] [AlgebraicGeometry.IsIntegral X] [Nontrivial X] :
    Nonempty (Separation p z) := by
  obtain ⟨a,ha⟩ := distinct_choices
    (fun (i : Index z) (a : Arc p (embed p i.1.val)) => a.genericPoint)
    (fun i => avoid p (embed p i.1.val) (embed_over p i.1.val))
  exact ⟨⟨a,ha⟩⟩

namespace Separation
variable {p z} (s : Separation p z)

open scoped Classical in
def genericSupport : Finset (ClosedPoint (extended (Generic F) p)) :=
  Finset.univ.image fun i => (s.arc i).genericPoint

theorem mem_support (i : Index z) : (s.arc i).genericPoint ∈ s.genericSupport := by
  classical
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem generic_degree (hz : z ∈ effective X) :
    degree (structureMap _ p) (reduced s.genericSupport) = degree p z := by
  classical
  rw [genericSupport,reduced,Finset.sum_image s.inj.injOn,map_sum,Fintype.sum_sigma]
  have eq := congrArg (degree p) (sum_count hz)
  rw [map_sum, ← Finset.sum_coe_sort] at eq
  refine (Finset.sum_congr rfl fun x _ => ?_).trans eq
  simp only [Arc.generic_degree, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    map_nsmul]
  rw [degree_point]
  rfl

end Separation
end
end ConjectureE.Disc
