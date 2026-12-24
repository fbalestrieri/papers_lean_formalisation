import ConjectureE.Hypersurface.TangentBasis

/-! # Algebraic lifting of all ambient derivations -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

variable {k S A : Type} [CommRing k] [CommRing S] [Algebra k S] [CommRing A]

/-- Every derivation of the base has an extension to the given ring. -/
def ExtendsDerivations (k : Type) [CommRing k] [Algebra k S] (q : S →+* A) : Prop :=
  ∀ δ : Derivation k S S, ∃ D : A →+ A,
    (∀ a b, D (a*b) = a * D b + b * D a) ∧ ∀ s, D (q s) = q (δ s)

end
end ConjectureE.GeometricCohomology.Lefschetz
