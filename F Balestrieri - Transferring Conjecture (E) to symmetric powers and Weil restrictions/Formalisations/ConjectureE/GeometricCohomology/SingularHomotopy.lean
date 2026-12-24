import ConjectureE.GeometricCohomology.ExtendSingular
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! # Homotopy invariance of singular cohomology -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Cohomology

open CategoryTheory AlgebraicTopology

variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}

variable {f : C ⟶ D}

open CategoryTheory.Limits
open scoped Simplicial
variable {X Y Z : TopCat.{0}}

/-- A chain homotopy furnishes an explicit coboundary between
the pullbacks of any cocycle. -/
theorem homotopy_coboundary {g : C ⟶ D} (h : Homotopy f g)
    (x : cocycles D K n) :
    d C K (n-1) n (x.val.comp (h.hom (n-1) n).hom) =
      res f K n x.val - res g K n x.val := by
  ext y
  have he := h.comm n
  rw [dNext_nat,Homotopy.prevD_chainComplex] at he
  have hz : x.val ((D.d (n+1) n).hom ((h.hom n (n+1)).hom y)) = 0 :=
    DFunLike.congr_fun (show d D K n (n+1) x.val = 0 from x.property) _
  change x.val ((h.hom (n-1) n).hom ((C.d n (n-1)).hom y)) =
    x.val ((f.f n).hom y) - x.val ((g.f n).hom y)
  rw [he,ModuleCat.hom_add,ModuleCat.hom_add,ModuleCat.hom_comp,ModuleCat.hom_comp,
    LinearMap.add_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    map_add,map_add,hz,add_zero,add_sub_cancel_right]

theorem homotopy_pull {g : C ⟶ D} (h : Homotopy f g) (z : H D K n) :
    pull f K n z = pull g K n z := by
  obtain ⟨x,rfl⟩ := (boundaries D K n).mkQ_surjective z
  apply sub_eq_zero.mp
  change cls (cycleMap f (RingHom.id K) n x) - cls (cycleMap g (RingHom.id K) n x) = 0
  rw [cls,cls,← map_sub]
  exact (cls_zero _).mpr ⟨_,homotopy_coboundary h x⟩

abbrev restrict (i : Y ⟶ X) (K : Type) [CommRing K] (n : ℕ) :=
  pull (push i) K n

theorem restrict_homotopy {i j : Y ⟶ X} (h : TopCat.Homotopy i j)
    (z : Singular X K n) : restrict i K n z = restrict j K n z :=
  homotopy_pull (h.singularChainComplexFunctorObjMap (ModuleCat.of ℤ ℤ)) z

theorem restrict_id (z : Singular X K n) : restrict (𝟙 X) K n z = z := by
  obtain ⟨x,rfl⟩ := (boundaries (chains X) K n).mkQ_surjective z
  rw [restrict,push,CategoryTheory.Functor.map_id]
  rfl

theorem restrict_comp (i : Z ⟶ Y) (j : Y ⟶ X) (z : Singular X K n) :
    restrict (i ≫ j) K n z = restrict i K n (restrict j K n z) := by
  obtain ⟨x,rfl⟩ := (boundaries (chains X) K n).mkQ_surjective z
  rw [restrict,push,Functor.map_comp]
  rfl

end Node.Cohomology

end
end ConjectureE.GeometricCohomology
