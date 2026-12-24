import Nyll.ClassFieldTheory.Algebra.Brauer.RestrictionNaturality
import Nyll.GaloisCohomology.Topology.DiscreteOriginalH2Naturality
import ConjectureE.SheafLift.FieldCohomology

/-! # From finite continuous cohomology to the small étale site -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

namespace FieldCohomology

open ClassFieldTheory.Brauer ContinuousCohomology
attribute [local instance] field_etale
attribute [local instance high] Rep.hV2

variable {k K l L : Type} [Field k] [Field K] [Field l] [Field L]
    [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    [Algebra l L] [FiniteDimensional l L] [IsGalois l L]

abbrev Rel (k K : Type) [Field k] [Field K] [Algebra k K] :=
  arithmeticCohomology 2 (galoisUnitsRep k K)

def finiteEquiv (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] :
    Rel k K ≃+ H k K :=
  discreteTopRepH2Equiv (Rep.ofAlgebraAutOnUnits k K)

def finiteMap (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K] : Rel k K →+ Brauer (space k) :=
  (toBrauer k K).comp (finiteEquiv k K).toAddMonoidHom

theorem finiteMap_injective (k K : Type) [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [IsGalois k K] : Function.Injective (finiteMap k K) :=
  (injective k K).comp (finiteEquiv k K).injective

def mappedUnits (r : Gal(L/l) →ₜ* Gal(K/k)) (i : K →+* L)
    (e : ∀ g t, i (r g t) = g (i t)) :
    Rep.res r.toMonoidHom (Rep.ofAlgebraAutOnUnits k K) ⟶ Rep.ofAlgebraAutOnUnits l L := by
  apply Rep.ofHom
  refine ⟨(Units.map i.toMonoidHom).toAdditive.toIntLinearMap,?_⟩
  intro σ
  apply LinearMap.ext
  intro a
  exact Additive.toMul.injective (Units.ext (e σ (Additive.toMul a).val))

theorem finiteMap_baseChange (x : Rel k K) (f : k →+* l)
    (r : Gal(L/l) →ₜ* Gal(K/k)) (i : K →+* L)
    (hi : ∀ t, i (algebraMap k K t) = algebraMap l L (f t))
    (e : ∀ g t, i (r g t) = g (i t)) :
    finiteMap l L (ContinuousCohomology.map r (galoisUnitsMap r i e) 2 x) =
      brauerPullback (spec f) (finiteMap k K x) := by
  have E := map_eq_of_values 2 (galoisUnitsMap r i e)
    (discreteTopRepMap r (mappedUnits r i e)) (fun _ => rfl) (fun _ => rfl)
  rw [E]
  change toBrauer l L (discreteTopRepH2Equiv (Rep.ofAlgebraAutOnUnits l L)
    (ContinuousCohomology.map r (discreteTopRepMap r (mappedUnits r i e)) 2 x)) = _
  rw [discreteTopRepH2Equiv_map]
  exact baseChange (finiteEquiv k K x) f i r.toMonoidHom hi e (mappedUnits r i e) (fun _ => rfl)

abbrev Stage (k : Type) [Field k] := FiniteGaloisIntermediateField k (SeparableClosure k)

open Field.absoluteGaloisGroup

def Over (f : k →+* l) (E : Stage k) (F : Stage l) : Prop :=
  ∀ x : E, separableClosureLift f (x : SeparableClosure k) ∈ F.toIntermediateField

theorem over_exists (f : k →+* l) (E : Stage k) : ∃ F : Stage l, Over f E F := by
  obtain ⟨α,hα⟩ := Field.exists_primitive_element k E
  let j := (separableClosureLift f).comp E.toIntermediateField.val.toRingHom
  let F : Stage l := FiniteGaloisIntermediateField.adjoin l ({j α} : Set (SeparableClosure l))
  refine ⟨F,fun x => ?_⟩
  change j x ∈ F.toIntermediateField
  have hx : x ∈ IntermediateField.adjoin k ({α} : Set E) := by rw [hα]; trivial
  refine IntermediateField.adjoin_induction k
    (p := fun y _ => j y ∈ F.toIntermediateField) ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    rw [show y = α from hy]
    exact FiniteGaloisIntermediateField.subset_adjoin l ({j α} : Set (SeparableClosure l))
      (Set.mem_singleton _)
  · intro t
    change separableClosureLift f (E.toIntermediateField.val (algebraMap k E t)) ∈ _
    rw [AlgHom.commutes,separableClosureLift_algebraMap]
    exact F.toIntermediateField.algebraMap_mem _
  · intro u v _ _ hu hv
    rw [map_add]
    exact F.toIntermediateField.add_mem hu hv
  · intro u _ hu
    rw [map_inv₀]
    exact F.toIntermediateField.inv_mem hu
  · intro u v _ _ hu hv
    rw [map_mul]
    exact F.toIntermediateField.mul_mem hu hv

theorem compare {f : k →+* l} {E : Stage k} {F : Stage l} (h : Over f E F)
    (x : relativeBr E) :
    ∃ y : relativeBr F, finiteInflation F y = ClassFieldTheory.Brauer.restrict f (finiteInflation E x) ∧
      finiteMap l F y = brauerPullback (spec f) (finiteMap k E x) := by
  let i : E →+* F :=
    ((separableClosureLift f).comp E.toIntermediateField.val.toRingHom).codRestrict F.toIntermediateField h
  let r := stageRestriction f E F h
  have hi (t : k) : i (algebraMap k E t) = algebraMap l F (f t) := by
    apply F.toIntermediateField.val.injective
    change separableClosureLift f (E.toIntermediateField.val (algebraMap k E t)) =
      F.toIntermediateField.val (algebraMap l F (f t))
    rw [AlgHom.commutes,AlgHom.commutes,separableClosureLift_algebraMap]
  have e (g : Gal(F/l)) (t : E) : i (r g t) = g (i t) := by
    have surj : Function.Surjective (finiteGaloisRestriction F) :=
      AlgEquiv.restrictNormalHom_surjective (SeparableClosure l)
    obtain ⟨τ,rfl⟩ := surj g
    apply F.toIntermediateField.val.injective
    change separableClosureLift f (stageRestriction f E F h (finiteGaloisRestriction F τ) t) =
      (finiteGaloisRestriction F τ (i t) : SeparableClosure l)
    rw [stageRestriction_comp_finiteGaloisRestriction,finiteGaloisRestriction_commutes,
      finiteGaloisRestriction_commutes]
    exact separableMap_commutes f τ (t : SeparableClosure k)
  refine ⟨ContinuousCohomology.map r (galoisUnitsMap r i e) 2 x,?_,
    finiteMap_baseChange x f r i hi e⟩
  obtain ⟨z,rfl⟩ := ContinuousCohomology.π_surjective (galoisUnitsRep k E) 2 x
  have H := restrict_finiteInflation_eq_of_factor f E r i e
    (finiteGaloisRestriction F) F.toIntermediateField.val.toRingHom
    (finiteGaloisRestriction_commutes F) (stageRestriction_comp_finiteGaloisRestriction f E F h)
    (fun _ => rfl) z
  have eq := ConcreteCategory.congr_hom (ContinuousCohomology.π_map r (galoisUnitsMap r i e) 2) z
  simp only [ConcreteCategory.comp_apply] at eq
  rw [eq]
  exact H.symm

/-- Both presentations can be moved to a common finite Galois extension. -/
theorem common {E F : Stage k} (x : relativeBr E) (y : relativeBr F) :
    ∃ (T : Stage k) (u v : relativeBr T),
      finiteInflation T u = finiteInflation E x ∧ finiteMap k T u = finiteMap k E x ∧
      finiteInflation T v = finiteInflation F y ∧ finiteMap k T v = finiteMap k F y := by
  obtain ⟨A,hA⟩ := over_exists (RingHom.id k) E
  obtain ⟨B,hB⟩ := over_exists (RingHom.id k) F
  let T : Stage k := A ⊔ B
  have ha : Over (RingHom.id k) E T := fun t =>
    (show A.toIntermediateField ≤ T.toIntermediateField from
      (show A ≤ T from le_sup_left)) (hA t)
  have hb : Over (RingHom.id k) F T := fun t =>
    (show B.toIntermediateField ≤ T.toIntermediateField from
      (show B ≤ T from le_sup_right)) (hB t)
  obtain ⟨u,hu,hu'⟩ := compare ha x
  obtain ⟨v,hv,hv'⟩ := compare hb y
  have id : spec (RingHom.id k) = 𝟙 _ := Spec.map_id _
  rw [ClassFieldTheory.Brauer.restrict_id] at hu hv
  rw [id,brauerPullback_id] at hu' hv'
  exact ⟨T,u,v,hu,hu',hv,hv'⟩

/-- Two local or global classes have the same finite Galois representative. -/
def Related (a : Brauer (space k)) (b : Br k) : Prop :=
  ∃ (E : Stage k) (x : relativeBr E), finiteMap k E x = a ∧ finiteInflation E x = b

variable {a a' : Brauer (space k)} {b b' : Br k}

theorem Related.right (h : Related a b) (h' : Related a b') : b = b' := by
  obtain ⟨E,x,rfl,rfl⟩ := h
  obtain ⟨F,y,hy,rfl⟩ := h'
  obtain ⟨T,u,v,hx,hu,hv,he⟩ := common x y
  rw [← hx,← hv,finiteMap_injective k T (hu.trans (hy.symm.trans he.symm))]

theorem Related.add (h : Related a b) (h' : Related a' b') : Related (a+a') (b+b') := by
  obtain ⟨E,x,rfl,rfl⟩ := h
  obtain ⟨F,y,rfl,rfl⟩ := h'
  obtain ⟨T,u,v,hx,hu,hv,he⟩ := common x y
  exact ⟨T,u+v,by rw [map_add,hu,he],by rw [map_add,hx,hv]⟩

theorem Related.pull (h : Related a b) (f : k →+* l) :
    Related (brauerPullback (spec f) a) (ClassFieldTheory.Brauer.restrict f b) := by
  obtain ⟨E,x,rfl,rfl⟩ := h
  obtain ⟨F,hF⟩ := over_exists f E
  obtain ⟨y,hy,hy'⟩ := compare hF x
  exact ⟨F,y,hy',hy⟩

theorem related_exists [CharZero k] (x : Brauer (space k)) : ∃ y : Br k, Related x y := by
  letI : IsAlgClosed (SeparableClosure k) := IsSepClosed.isAlgClosed_of_perfectField _
  obtain ⟨E,v,hv⟩ := exists_level x (SeparableClosure k)
  refine ⟨_,E,(finiteEquiv k E).symm v,?_,rfl⟩
  change toBrauer k E (finiteEquiv k E ((finiteEquiv k E).symm v)) = x
  rw [AddEquiv.apply_symm_apply,hv]

def toContinuous (k : Type) [Field k] [CharZero k] : Brauer (space k) →+ Br k :=
  AddMonoidHom.mk' (fun x => (related_exists x).choose) fun x y =>
    (related_exists (x+y)).choose_spec.right
      ((related_exists x).choose_spec.add (related_exists y).choose_spec)

theorem toContinuous_natural [CharZero k] [CharZero l] (f : k →+* l) (x : Brauer (space k)) :
    toContinuous l (brauerPullback (spec f) x) =
      ClassFieldTheory.Brauer.restrict f (toContinuous k x) :=
  (related_exists _).choose_spec.right ((related_exists x).choose_spec.pull f)

theorem toContinuous_surjective (k : Type) [Field k] [CharZero k] :
    Function.Surjective (toContinuous k) := by
  intro b
  obtain ⟨E,x,rfl⟩ := exists_finiteInflation_eq b
  exact ⟨finiteMap k E x,(related_exists _).choose_spec.right ⟨E,x,rfl,rfl⟩⟩

end FieldCohomology

end
end ConjectureE.SheafLift
