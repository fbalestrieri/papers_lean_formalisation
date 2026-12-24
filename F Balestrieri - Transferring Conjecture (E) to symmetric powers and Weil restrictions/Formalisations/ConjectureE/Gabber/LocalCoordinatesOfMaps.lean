import ConjectureE.Gabber.LocalRingMaps

/-! # Homogeneous coordinates on local schemes -/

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

namespace Param
open ProjectiveSpace AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} {k : Type} [Field k] {m d : ℕ}

variable {c c' : k →+* R} {v w : Fin (m+1) → R} {q p : space R ⟶ P k m}

def Normal (c : k →+* R) (v : Fin (m+1) → R) (q : space R ⟶ P k m) : Prop :=
  ∃ (i : Fin (m+1)) (h : v i = 1), q = affinePoint c v i h

def Shows (c : k →+* R) (v : Fin (m+1) → R) (q : space R ⟶ P k m) : Prop :=
  ∃ u : Rˣ, Normal c (fun i => u.val * v i) q

theorem Normal.shows (h : Normal c v q) : Shows c v q := ⟨1,by simpa using h⟩

theorem Normal.over (h : Normal c v q) : q ≫ projectiveStructure k m = spec c := by
  obtain ⟨i,hi,rfl⟩ := h
  exact affinePoint_over ..

theorem Normal.change (h : Normal c v q) (f : R →+* S) :
    Normal (f.comp c) (f ∘ v) (spec f ≫ q) := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨i,by simp [hi],affinePoint_natural ..⟩

theorem Normal.scale (h : Normal c v q) (g : Normal c' w q) :
    ∃ r : Rˣ, ∀ i, w i = r.val * v i := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨j,hj,e⟩ := g
  have he := affinePoint_scale e
  have hu : IsUnit (w i) := isUnit_of_mul_isUnit_left
    (show IsUnit (w i * v j) by rw [← he,hj]; exact isUnit_one)
  exact ⟨hu.unit,he⟩

theorem Normal.unique (h : Normal c v q) (g : Normal c w p) (a : R)
    (e : ∀ i, w i = a * v i) : q = p := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨j,hj,rfl⟩ := g
  exact affinePoint_scaled c v w a e i j hi hj

theorem Shows.over (h : Shows c v q) : q ≫ projectiveStructure k m = spec c :=
  h.choose_spec.over

theorem Shows.change (h : Shows c v q) (f : R →+* S) :
    Shows (f.comp c) (f ∘ v) (spec f ≫ q) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨Units.map f.toMonoidHom u,by simpa only [Function.comp_def,map_mul] using hu.change f⟩

theorem Shows.scaled (h : Shows c v q) (r : Rˣ) (e : ∀ i, w i = r.val * v i) :
    Shows c w q := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u*r⁻¹,?_⟩
  simpa only [e,Units.val_mul,mul_assoc,Units.inv_mul_cancel_left] using hu

theorem Shows.unique (h : Shows c v q) (g : Shows c v p) : q = p := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨t,ht⟩ := g
  exact hu.unique ht (t.val*(u⁻¹).val) (by intro i; simp [mul_assoc])

theorem Shows.scale (h : Shows c v q) (g : Shows c' w q) :
    ∃ r : Rˣ, ∀ i, w i = r.val * v i := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨t,ht⟩ := g
  obtain ⟨b,hb⟩ := hu.scale ht
  refine ⟨t⁻¹ * b * u,fun i => ?_⟩
  simp only [Units.val_mul,mul_assoc,← hb i,Units.inv_mul_cancel_left]

end Param

end
end ConjectureE.Gabber
