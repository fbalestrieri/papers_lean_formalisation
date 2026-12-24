import ConjectureE.BrauerGeometry.ProductAnalytic
import ConjectureE.BrauerGeometry.ProductPurity
import ConjectureE.BrauerGeometry.ProductDistinct

/-! # Complex points of ordered powers and their configuration opens -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal EtaleScheme SheafLift
variable {k ι : Type} [Field k] {X V T U Y Z : Scheme.{0}}
    {p : X ⟶ space k} {s : T ⟶ space k} {π : ι → (T ⟶ X)}
    {t : space k ⟶ T} {x : space k ⟶ X}

open ProjectiveSpace ComplexPoints Topology TopologicalSpace
open GeometricCohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic
open GeometricCohomology.Node.Cohomology (Singular restrict)
open SheafLift.RootTrace

namespace Product
variable (h : Product p s π) (e : k →+* ℂ)

def coordinates : pointsAt e s ⟶ Topological.power ι (pointsAt e p) :=
  TopCat.ofHom ⟨fun z i => send e (π i) (h.over i) z,
    continuous_pi fun i => (send e (π i) (h.over i)).hom.continuous⟩

theorem coordinates_apply (z : pointsAt e s) (i : ι) :
    h.coordinates e z i = send e (π i) (h.over i) z := rfl

theorem coordinates_bijective : Function.Bijective (h.coordinates e) := by
  constructor
  · intro z w H
    apply forget_injective e s
    apply h.ext
    · rw [forget_over,forget_over]
    intro i
    rw [← forget_send e (π i) (h.over i),← forget_send e (π i) (h.over i)]
    exact congrArg (forget e p) (congrFun H i)
  intro w
  obtain ⟨a,⟨ha,hw⟩,_⟩ := h.universal (spec e) (fun i => forget e p (w i))
    (fun i => forget_over e p (w i))
  obtain ⟨z,hz⟩ := forget_onto e s a ha
  refine ⟨z,funext fun i => forget_injective e p ?_⟩
  rw [h.coordinates_apply,forget_send,hz]
  exact hw i

variable (hs : Variety s) (hp : Variety p)

include hs hp in
theorem coordinates_homeo : IsHomeomorph (h.coordinates e) := by
  obtain ⟨_,i,_,hi⟩ := (variety_extension s hs (spec e)).projective
  obtain ⟨_,j,_,hj⟩ := (variety_extension p hp (spec e)).projective
  haveI : CompactSpace (pointsAt e s) := GeometricCohomology.Lefschetz.Analytic.compact i hi
  haveI : T2Space (pointsAt e p) := GeometricCohomology.Lefschetz.Analytic.hausdorff j hj
  haveI : T2Space (Topological.power ι (pointsAt e p)) :=
    inferInstanceAs (T2Space (ι → pointsAt e p))
  exact isHomeomorph_iff_continuous_bijective.mpr
    ⟨(h.coordinates e).hom.continuous,h.coordinates_bijective e⟩

variable (j : U ⟶ T) [IsOpenImmersion j]
def orderedMap : pointsAt e (j ≫ s) ⟶ Topological.power ι (pointsAt e p) :=
  send e j rfl ≫ h.coordinates e

omit [IsOpenImmersion j] in
theorem orderedMap_proj (l : ι) :
    h.orderedMap e j ≫ Topological.proj (pointsAt e p) l =
      send e (j ≫ π l) (by rw [Category.assoc,h.over]) :=
  (send_comp e j rfl (π l) (h.over l) _).symm

theorem orderedMap_range (H : Distinct j π) (w : ι → pointsAt e p) :
    w ∈ Set.range (h.orderedMap e j) ↔ Function.Injective w := by
  obtain ⟨v,rfl⟩ := (h.coordinates_bijective e).2 w
  have h₁ : h.coordinates e v ∈ Set.range (h.orderedMap e j) ↔
      v ∈ Set.range (send e j (p := s) rfl) := by
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,(h.coordinates_bijective e).1 hz⟩
    rintro ⟨z,rfl⟩
    exact ⟨z,rfl⟩
  rw [h₁,send_range,H]
  have h₂ : (fun i => forget e s v ≫ π i) = forget e p ∘ h.coordinates e v :=
    funext fun i => (forget_send e (π i) (h.over i) v).symm
  rw [h₂]
  exact ⟨fun H a b e => H (congrArg (forget _ p) e),fun H => (forget_injective _ _).comp H⟩

end Product

end
end ConjectureE.BrauerGeometry.Ordered
