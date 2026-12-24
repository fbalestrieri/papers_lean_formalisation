import ConjectureE.Ultra.UltraStages
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.UnramifiedAbsolute

/-! # Cyclic stages over nonarchimedean local fields -/

open LocalFieldTheory LocalClassFieldTheory ClassFieldTheory.Brauer
open scoped ValuativeRel
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 110000

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [FiniteDimensional K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]

theorem henselian_integers : HenselianLocalRing 𝒪[L] := by
  letI : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪[L]) 𝒪[L] := (localCompleteDVF L).isAdicComplete
  constructor
  intro f hf x hx h
  exact HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal 𝒪[L]) f hf x hx (h.map _)

def local_model (s : L ≃ₐ[K] L) : Model s where
  A := 𝒪[K]
  B := 𝒪[L]
  F := 𝓀[K]
  G := 𝓀[L]
  hens := henselian_integers L
  j := algebraMap 𝒪[K] 𝒪[L]
  a := IsLocalRing.residue 𝒪[K]
  π := IsLocalRing.residue 𝒪[L]
  hp := IsLocalRing.residue_surjective
  red := RingHom.ext fun x => (IsLocalRing.ResidueField.algebraMap_residue x).symm
  σ := (galoisGroupIntegerRingEquivOfIsIntegralClosure K L s).toRingHom
  fixed := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    exact (galoisGroupIntegerRingEquivOfIsIntegralClosure_apply K L s
      (algebraMap 𝒪[K] 𝒪[L] x)).trans (s.commutes (x : K))
  τ := (galoisGroupResidueAlgEquivOfIsIntegralClosure K L s).toAlgHom
  e := RingHom.ext fun x =>
    (galoisGroupResidueFieldEquivOfIsIntegralClosure_residue K L s x).symm
  v := algebraMap 𝒪[L] L
  ev := rfl
  es := RingHom.ext (galoisGroupIntegerRingEquivOfIsIntegralClosure_apply K L s)

/-- The subextensions of degrees d and dn in the maximal
unramified extension give all the required cyclic stages. -/
theorem local_stages : HasStages (fun x : K => x ∈ 𝒪[K]) := by
  intro n d
  let E := localFiniteUnramifiedField K d d.pos
  let H := localFiniteUnramifiedField K (d * n) (d * n).pos
  letI : Algebra E H :=
    (IntermediateField.inclusion (unramifiedBrauerStage_le K
      (d := d) (e := d * n) (dvd_mul_right _ _))).toRingHom.toAlgebra
  haveI : IsScalarTower K E H := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsCyclic (H ≃ₐ[K] H) := by
    apply isCyclic_iff_exists_orderOf_eq_natCard.mpr
    rw [IsGalois.card_aut_eq_finrank,localFiniteUnramifiedField_finrank]
    exact ⟨_,localFiniteUnramifiedField_arithmeticFrobenius_order K _ (d * n).pos⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := H ≃ₐ[K] H)
  let S : Stage K n :=
    { L := E
      H := H
      g := g
      gen := hg
      deg := by rw [localFiniteUnramifiedField_finrank,localFiniteUnramifiedField_finrank]
      model := local_model K E (g.restrictNormal E) }
  exact ⟨S,localFiniteUnramifiedField_residue_finrank K _ d.pos,fun x hx => ⟨⟨x,hx⟩,rfl⟩⟩

end
end ConjectureE.Ultra
