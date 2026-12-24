import ConjectureE.GeometricCohomology.CompareNatural

/-! # Analytic transport of finite systems defined before complex base change -/

namespace ConjectureE.GeometricCohomology.Jet.Analytification.Comparison
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open EtaleScheme
open scoped unitInterval

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

variable {U V : Scheme.{0}} {u : U ⟶ Spec CField} {v : V ⟶ Spec CField}
    {x y z : Pt u}

variable [Smooth u] (i : U ⟶ V) {η : Spec CField ⟶ V} (hi : morphism x ≫ i = η)

/-- Comparison followed by the map of étale fundamental groups. In
particular, i may be the projection from a complex base change. -/
def geometric : FundamentalGroup (Pt u) x →* Fundamental η :=
  (pushFundamental i hi).comp (toEtale x)

end
end ConjectureE.GeometricCohomology.Jet.Analytification.Comparison
