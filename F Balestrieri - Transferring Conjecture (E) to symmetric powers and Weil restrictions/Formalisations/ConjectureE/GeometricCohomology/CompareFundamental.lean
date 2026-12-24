import ConjectureE.GeometricCohomology.CompareLifting

/-! # From analytic paths to isomorphisms of étale fibre functors -/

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

variable [Smooth u]

/-- Every homotopy class of paths gives an isomorphism of fibre functors
by lifting paths simultaneously to all finite étale schemes. -/
def path (γ : Path.Homotopic.Quotient x y) :
    fibreFunctor (morphism x) ≅ fibreFunctor (morphism y) :=
  NatIso.ofComponents (fun C => FintypeCat.equivEquivIso (along γ C))
    (fun f => FintypeCat.hom_ext _ _ (along_natural γ f))

theorem path_refl (x : Pt u) : path (.refl x) = Iso.refl _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext C
  exact FintypeCat.hom_ext _ _ (along_refl x C)

theorem path_trans (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z) :
    path (γ.trans δ) = path γ ≪≫ path δ := by
  apply Iso.ext
  apply NatTrans.ext
  funext C
  exact FintypeCat.hom_ext _ _ (along_trans γ δ C)

/-- The comparison homomorphism, with the multiplication convention of
the fundamental groupoid and the natural automorphism group. -/
def toEtale (x : Pt u) : FundamentalGroup (Pt u) x →* Fundamental (morphism x) where
  toFun g := path (FundamentalGroup.toPath g)
  map_one' := path_refl x
  map_mul' g h := path_trans (FundamentalGroup.toPath h) (FundamentalGroup.toPath g)

end
end ConjectureE.GeometricCohomology.Jet.Analytification.Comparison
