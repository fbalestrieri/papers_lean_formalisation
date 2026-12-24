import ConjectureE.ComparisonTheory.GodementDescent

/-! # The natural isomorphism between Godement and singular cohomology -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

open CategoryTheory TopologicalSpace Lefschetz.Support
open Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial

namespace Co

variable {X Y Z : TopCat.{0}} {x y : X} {K L : Type} [CommRing K] [CommRing L]
    {n m : ℕ}

variable (h : LocallyContractibleSpace X) (g : LocallyContractibleSpace Y)
    (f : Y ⟶ X) (φ : K →+* L) (k : ℕ)

theorem descend_natural (j r : ℕ) (e : r+j = k) (t : (Zs X K j).H r) :
    descend g L k j r e ((changeZ f φ j).map f.hom.continuous r t) =
      (changeZ f φ 0).map f.hom.continuous k (descend h K k j r e t) := by
  induction j generalizing r with
  | zero =>
    have e' : r = k := e
    subst r
    rfl
  | succ j ih =>
    rw [descend_step,descend_step,(row h K j).natural r (row g L j)
      (changeZ f φ j) (changeCo f φ j) (changeZ f φ (j+1)) f.hom.continuous rfl
      (change_step f φ j)]
    exact ih _ _ _

theorem toZero_natural (c : Cycle X K k) :
    toZeroCycles g L k (cycleMap (push f) φ k c) =
      (changeZ f φ 0).map f.hom.continuous k (toZeroCycles h K k c) := by
  exact descend_natural h g f φ k k 0 (Nat.zero_add k) ((Zs X K k).cls 0 (cycleSection X K k c))

variable [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]

def toZero (K : Type) [CommRing K] : Singular X K k →+ (Zs X K 0).H k :=
  QuotientAddGroup.lift (boundaries (chains X) K k).toAddSubgroup (toZeroCycles h K k) (by
    intro c hc
    exact (toZero_kernel h K k c).mpr (Submodule.Quotient.mk_eq_zero _ |>.mpr hc))

theorem toZero_bijective (K : Type) [CommRing K] : Function.Bijective (toZero h k K) := by
  constructor
  · intro s t e
    rw [← sub_eq_zero,← map_sub] at e
    apply sub_eq_zero.mp
    generalize s-t = u at *
    obtain ⟨c,rfl⟩ := (boundaries (chains X) K k).mkQ_surjective u
    exact (toZero_kernel h K k c).mp e
  · intro t
    obtain ⟨c,rfl⟩ := toZero_surj h K k t
    exact ⟨cls c,rfl⟩

def singularEquiv (K : Type) [CommRing K] :
    (System.constant X K).H k ≃+ Singular X K k :=
  (AddEquiv.ofBijective ((augment X K).map continuous_id k)
    (System.Hom.map_bijective (stalk_augment h) k)).trans
      (AddEquiv.ofBijective (toZero h k K) (toZero_bijective h k K)).symm

theorem toZero_equiv (s : (System.constant X K).H k) :
    toZero h k K (singularEquiv h k K s) = (augment X K).map continuous_id k s :=
  (AddEquiv.ofBijective (toZero h k K) (toZero_bijective h k K)).apply_symm_apply _

theorem natural (s : (System.constant X K).H k) :
    singularEquiv g k L ((System.constantMap f.hom.continuous φ.toAddMonoidHom).map
      f.hom.continuous k s) = induced (push f) φ k (singularEquiv h k K s) := by
  apply (toZero_bijective g k L).injective
  rw [toZero_equiv,← System.Hom.map_then,← change_augment,System.Hom.map_then _ _ continuous_id f.hom.continuous,
    ← toZero_equiv h]
  obtain ⟨c,hc⟩ := (boundaries (chains X) K k).mkQ_surjective (singularEquiv h k K s)
  rw [← hc]
  exact (toZero_natural h g f φ k c).symm

end Co

end Godement

end
end ConjectureE.GeometricCohomology
