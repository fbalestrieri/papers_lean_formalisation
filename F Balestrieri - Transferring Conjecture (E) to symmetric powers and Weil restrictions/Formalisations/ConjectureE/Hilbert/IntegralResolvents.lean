import ConjectureE.Hilbert.SeparableCentres
import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-! # Integral resolvents for finite Galois covers -/

open Polynomial MulAction
namespace ConjectureE.Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {ι : Type} {B : Type} [CommRing B] [IsDomain B]

theorem obstruction_minpoly [Algebra (Parameters ι) B] {b : B}
    (hi : IsIntegral (Parameters ι) b) (hb : b ∉ Set.range (algebraMap (Parameters ι) B)) :
    Obstruction (minpoly (Parameters ι) b) := by
  have ir := minpoly.irreducible hi
  refine ⟨minpoly.monic hi,?_,?_⟩
  · exact Irreducible.separable
      (((minpoly.monic hi).irreducible_iff_irreducible_map_fraction_map).mp ir)
  intro u hu
  have d := (irreducible_X_sub_C u).dvd_symm ir (dvd_iff_isRoot.mpr hu)
  have e := map_dvd (aeval b) d
  rw [minpoly.aeval,zero_dvd_iff,_root_.map_sub,aeval_X,aeval_C,sub_eq_zero] at e
  exact hb ⟨u,e.symm⟩

end
end ConjectureE.Hilbert
