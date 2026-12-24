import ConjectureE.SymmetricModels.DiscPoint
import ConjectureE.SymmetricModels.DiscSubstitution

/-! # A pencil of distinct equivariant points on a smooth variety -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open BrauerGeometry.Trace
open scoped PowerSeries
namespace Arcs
variable {F : Type} [Field F] [Algebra k F]

open PowerSeries
namespace Based
variable {ι : Type} [DecidableEq ι] {p : X ⟶ space F} {x : space F ⟶ X}
  (a : Based p x) (c : F →+* E) (i j : ι) (w : ι → E) (l : ι)

def path : space E⟦X⟧ ⟶ X :=
  spec (branch i j w l) ≫ spec (PowerSeries.map c) ≫ spec a.map ≫ a.j

theorem path_over :
    a.path c i j w l ≫ p = spec ((algebraMap E E⟦X⟧).comp c) := by
  simp only [path,Category.assoc,a.above,spec_comp]
  apply congrArg spec
  ext b
  simp [map_C,branch_constant]

theorem path_center :
    spec constantCoeff ≫ a.path c i j w l = spec c ≫ x := by
  rw [path,←Category.assoc,spec_comp,←Category.assoc,spec_comp]
  have e : (constantCoeff.comp (branch i j w l)).comp (PowerSeries.map c) =
      c.comp constantCoeff := by
    ext b
    change constantCoeff (branch i j w l (PowerSeries.map c b)) = c (constantCoeff b)
    rw [branch_origin,←coeff_zero_eq_constantCoeff_apply,coeff_map,
      coeff_zero_eq_constantCoeff_apply]
  rw [e,← spec_comp,Category.assoc,a.center]

theorem path_sign (hij : i ≠ j) :
    spec (rescale (-1)) ≫ a.path c i j w l = a.path c i j w (Equiv.swap i j l) := by
  have e : (rescale (-1)).comp (branch i j w l) = branch i j w (Equiv.swap i j l) :=
    RingHom.ext (branch_sign hij w l)
  rw [path,path,←Category.assoc,spec_comp,e]

theorem path_change {β : Equiv.Perm ι} (hi : β i = i) (hj : β j = j)
    (τ : E →+* E) (hw : ∀ l, τ (w l) = w (β l)) (hc : ∀ b, τ (c b) = c b) :
    spec (PowerSeries.map τ) ≫ a.path c i j w l = a.path c i j w (β l) := by
  have e : ((PowerSeries.map τ).comp (branch i j w l)).comp (PowerSeries.map c) =
      (branch i j w (β l)).comp (PowerSeries.map c) := by
    apply RingHom.ext
    intro b
    apply branch_change hi hj τ hw
    ext n
    rw [coeff_map,coeff_map,hc]
  rw [path,path,←Category.assoc,spec_comp,←Category.assoc,spec_comp,e,← spec_comp,Category.assoc]

theorem path_distinct [CharZero E] (hw : Function.Injective w) :
    Function.Injective (fun l =>
      spec (algebraMap E⟦X⟧ (SeriesField E)) ≫ a.path c i j w l) := by
  intro l m h
  have hd := branch_distinct i j hw (PowerSeries.map c (a.map a.t))
    (by rw [coeff_map,a.coeff_one,map_one])
  apply hd
  apply IsFractionRing.injective E⟦X⟧ (SeriesField E)
  simp only [path,←Category.assoc,cancel_mono,spec_comp] at h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) a.t

end Based

end Arcs
end
end ConjectureE.Symmetric
