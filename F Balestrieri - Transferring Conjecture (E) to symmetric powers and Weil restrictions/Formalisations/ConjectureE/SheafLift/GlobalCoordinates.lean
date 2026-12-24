import ConjectureE.SheafLift.HomogeneousValues

/-! # Triviality of the hyperplane class gives global homogeneous coordinates -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Projective
open ProjectiveSpace ConjectureEGeometry.AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

open Divisor Pic.Frame
variable {z : Pic.Rep (P k d)} {D : Frames z} {f : X ⟶ P k d}
    {A B : Type} [CommRing A] [CommRing B]
    {F : Pic.Frame (Pic.inverse f z)}

theorem records_map {l : Fin (d+1)} {p : space A ⟶ X} {x : A}
    (h : Records D F l p x) (g : A →+* B) :
    Records D F l (spec g ≫ p) (g x) := by
  obtain ⟨c,v,i,hi,he,a,rfl⟩ := h
  have ha : At (spec g ≫ p) F := fun _ ⟨t,e⟩ => a ⟨spec g t,e⟩
  have eg : (spec g ≫ p) ≫ f =
      affinePoint (g.comp c) (g ∘ v) i (by simp [hi]) := by
    rw [Category.assoc,he,spec,affinePoint_natural]
  refine ⟨g.comp c,g ∘ v,i,_,eg,ha,?_⟩
  rw [ratio_spec g a (through_change rfl (passes D he)),map_mul]
  rfl

theorem record_values (hD : Hyper D) (hF : F.test = Brauer.topTest X)
    (l : Fin (d+1)) :
    ∃ r : Γ(X,⊤), ∀ (A : Type) [CommRing A] (p : space A ⟶ X) (x : A),
      Records D F l p x → evalAt p r = x := by
  let R : Regular.Values X := {
    has := Records D F l
    uniq := records_unique hD
    restrict := records_map
    covers := by
      intro t
      obtain ⟨C,hC⟩ := coordinate_cover f
      obtain ⟨j,u,hu⟩ := C.openCover.exists_eq t
      obtain ⟨c,v,i,hi,e⟩ := hC j
      have ha : At (C.f j) F := by
        unfold At
        rw [hF]
        exact fun y _ => ⟨y,rfl⟩
      exact ⟨C.X j,C.f j,_,inferInstance,⟨u,hu⟩,c,v,i,hi,e,ha,rfl⟩ }
  exact R.glue

theorem coordinates_global (hD : Hyper D)
    (hz : cohomologicalPullback f 1 (Pic.cls z) = 0) :
    ∃ r : Fin (d+1) → Γ(X,⊤), ∀ (A : Type) [CommRing A] (p : space A ⟶ X) (c : k →+* A)
      (v : Fin (d+1) → A) (i : Fin (d+1)) (hi : v i = 1),
      p ≫ f = affinePoint c v i hi → ∃ u : Aˣ, ∀ j, evalAt p (r j) = u.val * v j := by
  rw [Pic.pull_cls,Pic.cls_zero] at hz
  obtain ⟨x,hx⟩ := hz
  let F : Pic.Frame (Pic.inverse f z) := ⟨Brauer.topTest X,inferInstanceAs
    (IsOpenImmersion (𝟙 X)),x,hx⟩
  choose r hr using record_values hD (F := F) rfl
  refine ⟨r,fun A _ p c v i hi h => ?_⟩
  have ha : At p F := fun t _ => ⟨t,rfl⟩
  exact ⟨Pic.Frame.ratio ha (through_change rfl (passes D h)),fun j =>
    hr j A p _ ⟨c,v,i,hi,h,ha,rfl⟩⟩

end
end ConjectureE.SheafLift.Projective
