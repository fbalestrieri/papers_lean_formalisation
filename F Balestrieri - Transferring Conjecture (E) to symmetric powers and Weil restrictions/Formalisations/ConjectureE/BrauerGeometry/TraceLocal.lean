import ConjectureE.Hensel.HenselPoints

/-! # Rigidity of an étale lift from a local ring -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open IsLocalRing

theorem over_local [IsLocalRing R] (i : Y ⟶ X) [IsOpenImmersion i] (x : space R ⟶ X)
    (h : x (closedPoint R) ∈ Set.range i) : ∃ y : space R ⟶ Y, y ≫ i = x := by
  have H : Set.range x ⊆ Set.range i := by
    rintro _ ⟨t,rfl⟩
    exact ((specializes_closedPoint t).map x.continuous).mem_open i.isOpenMap.isOpen_range h
  exact ⟨_,IsOpenImmersion.lift_fac i x H⟩

theorem etale_local_equal [IsLocalRing R] (f : X ⟶ Y) [Etale f] {a b : space R ⟶ X}
    (h : a ≫ f = b ≫ f) (e : spec (residue R) ≫ a = spec (residue R) ≫ b) :
    a = b := by
  let t := pullback.lift a b h
  have he : spec (residue R) ≫ t = spec (residue R) ≫ a ≫ pullback.diagonal f := by
    apply pullback.hom_ext <;>
      simp only [t,Category.assoc,pullback.lift_fst,pullback.lift_snd,
        pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id,e]
  have hc : spec (residue R) (closedPoint (ResidueField R)) = closedPoint R :=
    comap_closedPoint (residue R)
  have hx : t (closedPoint R) ∈ Set.range (pullback.diagonal f) := by
    rw [← hc,← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  obtain ⟨x,hx⟩ := over_local (pullback.diagonal f) t hx
  calc
    a = t ≫ pullback.fst f f := (pullback.lift_fst ..).symm
    _ = t ≫ pullback.snd f f := by rw [← hx, Category.assoc, Category.assoc,
      pullback.diagonal_fst,pullback.diagonal_snd]
    _ = b := pullback.lift_snd ..

theorem etale_fixed [HenselianLocalRing R] {σ : R →+* R}
    (hσ : ∀ a, residue R (σ a) = residue R a)
    (f : X ⟶ Y) [Etale f] (y : space R ⟶ Y) (hy : spec σ ≫ y = y)
    (x : space (ResidueField R) ⟶ X) (hx : x ≫ f = spec (residue R) ≫ y) :
    ∃ z : space R ⟶ X, z ≫ f = y ∧ spec σ ≫ z = z := by
  obtain ⟨z,hz,_⟩ := Hensel.lift (residue R) residue_surjective f y x hx
  refine ⟨z,hz,etale_local_equal f (by rw [Category.assoc,hz,hy]) ?_⟩
  rw [← Category.assoc,spec_comp,show (residue R).comp σ = residue R from RingHom.ext hσ]

end
end ConjectureE.BrauerGeometry.Trace
