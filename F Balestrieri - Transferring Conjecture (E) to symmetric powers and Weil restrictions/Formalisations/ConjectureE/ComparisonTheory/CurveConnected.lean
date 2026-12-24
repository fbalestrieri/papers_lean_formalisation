import ConjectureE.ComparisonTheory.CurveTransport

/-! # Propagation of path connectedness through product charts -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.BundleLeray

open CategoryTheory TopologicalSpace Topology Filter
open Direct Cohomology Excision Subdivision
open scoped Simplicial

variable {X Y B C : TopCat.{0}} {f : X ⟶ B} {q : Y ⟶ C} {g : Y ⟶ X}
    {h : C ⟶ B} {s : C ⟶ Y} {K : Type} [CommRing K] {n k : ℕ}

variable {F G : TopCat.{0}} {U V W : Set B} {P Q : Set C}

namespace Box

variable (b : Box f U F)

def toFibre (u : U) : F ⟶ fibre f u.val :=
  TopCat.ofHom ⟨fun t => ⟨(b.e.symm (u,t)).val,b.inv u t⟩,
    ((b.e.symm.continuous.comp (continuous_const.prodMk continuous_id)).subtype_val).subtype_mk _⟩

def fromFibre (u : U) : fibre f u.val ⟶ F :=
  TopCat.ofHom ⟨fun z => (b.e (atPoint f u.property z)).2,
    (b.e.continuous.comp (atPoint f u.property).hom.continuous).snd⟩

theorem toFibre_fromFibre (u : U) : b.toFibre u ≫ b.fromFibre u = 𝟙 F := by
  apply TopCat.ext
  intro z
  exact congrArg Prod.snd (b.e.apply_symm_apply (u,z))

theorem fromFibre_toFibre (u : U) : b.fromFibre u ≫ b.toFibre u = 𝟙 (fibre f u.val) := by
  apply TopCat.ext
  intro z
  have he : u = (b.e (atPoint f u.property z)).1 :=
    Subtype.ext ((show f z.val = u.val from z.property).symm.trans (b.fst (atPoint f u.property z)).symm)
  apply Subtype.ext
  change (b.e.symm (u,(b.e (atPoint f u.property z)).2)).val = z.val
  rw (occs := .pos [1]) [he]
  rw [Prod.mk.eta,b.e.symm_apply_apply]
  rfl

include b in
theorem connected (u : U) : PathConnectedSpace (fibre f u.val) ↔ PathConnectedSpace F := by
  constructor
  · intro h
    have hu : Function.Surjective (b.fromFibre u) :=
      fun z => ⟨_,congrArg (fun m : F ⟶ F => m z) (b.toFibre_fromFibre u)⟩
    exact hu.pathConnectedSpace (b.fromFibre u).hom.continuous
  · intro h
    have hu : Function.Surjective (b.toFibre u) :=
      fun z => ⟨_,congrArg (fun m : fibre f u.val ⟶ fibre f u.val => m z)
        (b.fromFibre_toFibre u)⟩
    exact hu.pathConnectedSpace (b.toFibre u).hom.continuous

end Box

theorem LocalProduct.path_connected [PreconnectedSpace B] (hf : LocalProduct f)
    (x : B) (hx : PathConnectedSpace (fibre f x)) : ∀ z, PathConnectedSpace (fibre f z) := by
  refine spread (C := B) (S := {z | PathConnectedSpace (fibre f z)}) ?_ x hx
  intro z
  obtain ⟨U,hu,hz,F,e,he⟩ := hf z
  let b : Box f U F := ⟨e,he⟩
  filter_upwards [hu.mem_nhds hz] with t ht using
    (b.connected ⟨t,ht⟩).trans (b.connected ⟨z,hz⟩).symm

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
