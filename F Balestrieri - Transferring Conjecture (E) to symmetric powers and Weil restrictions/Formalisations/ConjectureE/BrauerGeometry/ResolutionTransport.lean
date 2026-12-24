import ConjectureE.BrauerGeometry.MinorsFlat

/-! # Transporting a resolution along an isomorphism over the base -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.BrauerGeometry.Resolution
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

variable {X Y S : Scheme.{0}}
open Scheme.IdealSheafData

theorem nonempty_complement [IsReduced X] (K : X.IdealSheafData) (x : K.blowUp) :
    Nonempty (Scheme.Opens.toScheme K.support.compl) := by
  by_contra hn
  have he : K = ⊥ := support_eq_top_iff.mp (top_unique (by
    intro y _
    by_contra h
    exact hn ⟨⟨y,h⟩⟩))
  obtain ⟨_,⟨U,hU,rfl⟩,hx,-⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (K.blowUpπ x)) isOpen_univ
  let A : X.affineOpens := ⟨U,hU⟩
  have hx' : x ∈ (K.blowUpπ ⁻¹ᵁ A.1 : Set K.blowUp) := hx
  rw [← blowUp.iUnion_range_chart K A] at hx'
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx'
  have hb : K.ideal A = ⊥ := by rw [he,ideal_bot]; rfl
  exact Minors.chart_ne K A a ha (Ideal.mem_bot.mp (hb ▸ a.property))

theorem transport [IsReduced X] (q : X ⟶ S) [LocallyOfFinitePresentation q] (f : Y ⟶ X) [Smooth (f ≫ q)]
    [IsIso (f ∣_ q.smoothLocus)] (x : q.smoothLocus) (K : X.IdealSheafData)
    (e : Y ≅ K.blowUp) (he : e.hom ≫ K.blowUpπ = f) :
    Smooth (K.blowUpπ ≫ q) ∧ IsIso (K.blowUpπ ∣_ q.smoothLocus) ∧
      Nonempty (Scheme.Opens.toScheme K.support.compl) := by
  have h : K.blowUpπ = e.inv ≫ f := by rw [← he,Iso.inv_hom_id_assoc]
  refine ⟨?_,?_,?_⟩
  · rw [h,Category.assoc]
    infer_instance
  · rw [h,morphismRestrict_comp]
    infer_instance
  · let y := inv (f ∣_ q.smoothLocus) x
    exact nonempty_complement K (e.hom y.1)

end
end ConjectureE.BrauerGeometry.Resolution
