import ConjectureE.ProjectiveSpace.FiniteProjective

/-! # Generating a sheaf of ideals by sections of one common twist -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.SymmetricPowerCharts
namespace ConjectureE.BrauerGeometry.BlowUp
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3500

open ProjectiveSpace Scheme.IdealSheafData
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {n : ℕ} {X Y : Scheme.{0}}
    (j : X ⟶ Proj (projGrading k n)) [IsAffineHom j] (K : X.IdealSheafData)
local notation "I" => Fin (n+1)
local notation "L" => standardEquations j
local notation "D" => projectiveRings j

abbrev base (i : I) : X.affineOpens := ⟨((L).U i).val, affine_chart j _⟩

abbrev sections (i : I) := K.ideal (base j i)

/-- Local generators of the same twist on all standard affine opens. -/
structure Generators where
  T : Type
  finite : Finite T
  deg : ℕ
  a : ∀ i : I, T → sections j K i
  compatible : ∀ t, (L).Compatible deg (fun i => (a i t).val)
  span : ∀ i, Ideal.span (Set.range fun t => (a i t).val) = sections j K i

attribute [instance] Generators.finite

theorem clear_ideal (i l : I) {d : ℕ} {a : ∀ i, (L).R i}
    (ha : (L).Compatible d a) (hl : a l ∈ sections j K l) :
    ∃ r : ℕ, ∀ e ≥ r, (L).s i l ^ e * a i ∈ sections j K i := by
  let V := (L).U i ⊓ (L).U l
  let U : X.affineOpens := ⟨V.val,affine_chart j V⟩
  let f := (D).res (inf_le_left : V ≤ (L).U i)
  let g := (D).res (inf_le_right : V ≤ (L).U l)
  have he : (sections j K i).map f = K.ideal U :=
    K.map_ideal (U := U) (V := base j i) (show V ≤ (L).U i from inf_le_left)
  have hg : (sections j K l).map g = K.ideal U :=
    K.map_ideal (U := U) (V := base j l) (show V ≤ (L).U l from inf_le_right)
  have hc : f (a i) ∈ (sections j K i).map f := by
    rw [he,← hg,show f (a i) = f ((L).s i l) ^ d * g (a l) from
      ha i l inf_le_left inf_le_right]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem g hl)
  letI := f.toAlgebra
  haveI : IsLocalization.Away ((L).s i l) ((D).ring V) := by
    have H := (L).loc i l (le_refl _)
    rw [ChartRings.res_id,RingHom.id_apply] at H
    exact H

  obtain ⟨_,⟨r,rfl⟩,hr⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers ((L).s i l))
      ((D).ring V) (sections j K i) (a i)).mp hc
  refine ⟨r,fun e he' => ?_⟩
  rw [← Nat.sub_add_cancel he',pow_add,mul_assoc]
  exact Ideal.mul_mem_left _ _ hr

theorem extend_ideal (l : I) (b : sections j K l) :
    ∃ r : ℕ, ∀ e ≥ r, ∃ a : ∀ i, sections j K i,
      (L).Compatible e (fun i => (a i).val) ∧ a l = b := by
  obtain ⟨d,h⟩ := (L).extend l b.val
  obtain ⟨u,hu,he⟩ := h d le_rfl
  choose r hr using fun i => clear_ideal j K i l hu (he.symm ▸ b.property)
  obtain ⟨m,hm⟩ := Finite.exists_le r
  refine ⟨m+d,fun e h => ?_⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ e by omega)
  refine ⟨fun i => ⟨_,hr i t ((hm i).trans (by omega))⟩,
    Equations.Compatible.mul _ ((L).coord_compatible t l) hu,Subtype.ext ?_⟩
  change (L).s l l ^ t * u l = _
  rw [Equations.diag,one_pow,one_mul,he]

theorem finite_generators [IsLocallyNoetherian X] (i : I) :
    ∃ T : Finset ((L).R i), ∃ a : ↥T → sections j K i,
      Ideal.span (Set.range fun t => (a t).val) = sections j K i := by
  haveI := IsLocallyNoetherian.component_noetherian (base j i)
  obtain ⟨T,hT⟩ := IsNoetherian.noetherian (sections j K i)
  change Ideal.span (T : Set _) = sections j K i at hT
  have he := Ideal.span_le.mp hT.le
  refine ⟨T,fun t => ⟨_,he t.property⟩,?_⟩
  apply Eq.trans _ hT
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact t.property
  intro hx
  exact ⟨⟨x,hx⟩,rfl⟩

theorem generators [IsLocallyNoetherian X] : Nonempty (Generators j K) := by
  classical
  choose T a ha using finite_generators j K
  let S := Σ i : I, ↥(T i)
  choose r hr using fun t : S => extend_ideal j K t.1 (a t.1 t.2)
  obtain ⟨d,hd⟩ := Finite.exists_le r
  choose b hb he using fun t => hr t d (hd t)
  refine ⟨⟨S,inferInstance,d,fun i t => b t i,hb,fun i => le_antisymm ?_ ?_⟩⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact (b t i).property
  · apply (ha i).symm.le.trans
    apply Ideal.span_mono
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨i,t⟩,congrArg Subtype.val (he ⟨i,t⟩)⟩

end
end ConjectureE.BrauerGeometry.BlowUp
