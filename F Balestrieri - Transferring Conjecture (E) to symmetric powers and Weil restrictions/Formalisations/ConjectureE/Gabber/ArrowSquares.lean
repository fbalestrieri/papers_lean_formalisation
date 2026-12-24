import ConjectureE.Gabber.LocalArrows

/-! # Lifting commutative squares to affine charts with primitives -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

namespace Probe.Map
variable {U V : Probe X} [Algebra U.R S] [Algebra.Etale U.R S]
    [Algebra V.R T] [Algebra.Etale V.R T]

def baseChange (f : U.Map V) (g : S →+* T)
    (e : g.comp (algebraMap U.R S) = (algebraMap V.R T).comp f.hom) :
    (U.refine S).Map (V.refine T) where
  hom := g
  comm := by
    change spec g ≫ spec (algebraMap U.R S) ≫ U.map = spec (algebraMap V.R T) ≫ V.map
    rw [← Category.assoc,spec_comp,e,← spec_comp,Category.assoc,f.comm]

end Probe.Map

namespace Arrow

def factor (l : Arrow b c) {U : Probe X} (f : b.P.Map U) (g : U.Map c.P)
    (he : f.thenMap g = l.base) : Arrow (b.along f) c where
  base := g
  lift := l.lift
  eqn := by
    change _ = res _ g.site (res _ f.site b.prim) - c.prim
    rw [res_comp,← Probe.Map.site_comp,he,l.eqn]

theorem along_factor (l : Arrow b c) {U : Probe X} (f : b.P.Map U) (g : U.Map c.P)
    (he : f.thenMap g = l.base) :
    (along b f).trans (l.factor f g he) = l := by
  refine ext he ?_
  simp only [trans,along,factor,map_zero,zero_add]

variable [Algebra b.R S] [Algebra.Etale b.R S] [Algebra c.R T] [Algebra.Etale c.R T]

def baseChange (l : Arrow b c) (g : S →+* T)
    (e : g.comp (algebraMap b.R S) = (algebraMap c.R T).comp l.hom) :
    Arrow (b.refine S) (c.refine T) :=
  (l.trans (inc c T)).factor (b.P.inc S) (l.base.baseChange g e) (Probe.Map.ext e)

theorem baseChange_eq (l : Arrow b c) (g : S →+* T)
    (e : g.comp (algebraMap b.R S) = (algebraMap c.R T).comp l.hom) :
    (inc b S).trans (l.baseChange g e) = l.trans (inc c T) :=
  along_factor _ _ _ _

open scoped TensorProduct

theorem square (l : Arrow b c) (S : Type) [CommRing S] [Algebra b.R S]
    [Algebra.Etale b.R S] [Module.FaithfullyFlat b.R S] :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra c.R T) (_ : Algebra.Etale c.R T)
      (_ : Module.FaithfullyFlat c.R T) (g : Arrow (b.refine S) (c.refine T)),
      (inc b S).trans g = l.trans (inc c T) := by
  letI : Algebra b.R c.R := l.hom.toAlgebra
  let g := (Algebra.TensorProduct.includeRight : S →ₐ[b.R] c.R ⊗[b.R] S).toRingHom
  have he : g.comp (algebraMap b.R S) =
      (algebraMap c.R (c.R ⊗[b.R] S)).comp l.hom :=
    (Algebra.TensorProduct.includeRight : S →ₐ[b.R] c.R ⊗[b.R] S).comp_algebraMap.trans
      (IsScalarTower.algebraMap_eq b.R c.R (c.R ⊗[b.R] S))
  exact ⟨c.R ⊗[b.R] S,_,_,_,inferInstance,l.baseChange g he,l.baseChange_eq g he⟩

end Arrow

end Twist

end
end ConjectureE.Gabber
