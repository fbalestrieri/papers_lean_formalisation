import ConjectureE.Implicit.LocalImplicit
import ConjectureE.Implicit.PlaneDivision

/-! # Division with a lift over the entire local ring -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
open FiniteSupport
namespace Deformation
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R[X] S] (b : PowerBasis R[X] S)

variable (t w : R) (G : S) (m N D : ℕ)

variable {O : Type} [CommRing O] [IsLocalRing O] [CharZero (IsLocalRing.ResidueField O)]
    (a : R →+* O)

theorem solve_local_system (hw : a w = 0) :
    ∃ (B : Type) (_ : CommRing B) (s : MvPolynomial (Vars b m N D) R →+* B) (e : B →+* O),
      (s.comp C).Etale ∧ e.comp s = a.comp constantCoeff ∧
        ∀ i : Vars b m N D, s (component (part b i) (system b t w G m N D)) = 0 := by
  let r := (IsLocalRing.residue O).comp a
  have hr : r w = 0 := by simp [r,hw]
  apply solve_local a _ (part b)
  · intro i
    rw [system_origin,show scalar S w = base R S (Polynomial.C w) from rfl,
      map_neg,part_scalar,map_neg,map_mul a w,hw,zero_mul,neg_zero]
  intro v hv
  refine triangular (fun i : Vars b m N D => i.1.val) (width m N D)
    (fun i => Nat.le_of_lt_succ i.1.isLt) _ (diagonal b t w G m N D r hr) ?_ hv
  intro i j h e
  rw [entries b t w G m N D r hr i j e]
  simp [Ne.symm h]

theorem local_solution (t' : R) (Z : S) (hw : a w = 0)
    {k : ℕ} (hk : k ≤ N) (cost : Cost b k) :
    ∃ (E : Solution b t w G m N D t' Z ((IsLocalRing.residue O).comp a))
      (j : E.B →+* O), j.comp E.s = a.comp constantCoeff := by
  let r := (IsLocalRing.residue O).comp a
  have hr : r w = 0 := by simp [r,hw]
  obtain ⟨A,_,s,e,et,hs,h⟩ := solve_local_system b t w G m N D a hw
  obtain ⟨d,hd,hz⟩ := (avoids_loci b t w Z m N D r hr hk cost t').nonzero
  let B := Localization.Away (s d)
  let i := algebraMap A B
  have hu : IsUnit (e (s d)) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit,← RingHom.comp_apply e,
      hs,← RingHom.comp_apply,residue_origin]
    exact hd.symm ▸ one_ne_zero
  let j : B →+* O := IsLocalization.Away.lift (s d) hu
  have he : j.comp (i.comp s) = a.comp constantCoeff := by
    rw [← RingHom.comp_assoc,show j.comp i = e from RingHom.ext
      (fun z => IsLocalization.Away.lift_eq _ hu z),hs]
  refine ⟨⟨B,i.comp s,(IsLocalRing.residue O).comp j,?_,?_,?_,?_⟩,j,he⟩
  · rw [RingHom.comp_assoc]
    exact RingHom.Etale.stableUnderComposition _ _ et (RingHom.etale_algebraMap.mpr
      (Algebra.Etale.of_isLocalizationAway (s d)))
  · rw [RingHom.comp_assoc,he,residue_origin]
  · intro l
    rw [RingHom.comp_apply,h,map_zero]
  intro T _ _ f φ hf
  apply hz T φ
  rw [← RingHom.comp_apply,hf,RingHom.comp_apply,RingHom.comp_apply]
  exact ((IsLocalization.Away.algebraMap_isUnit (S := B) (s d)).map f).ne_zero

theorem local_division (P : Movement b) (hw : a P.w = 0) :
    ∃ (E : Division b P m ((IsLocalRing.residue O).comp a)) (j : E.A.B →+* O),
      j.comp E.structureMap = a := by
  obtain ⟨Z,hZ⟩ := P.determinant
  obtain ⟨k,cost⟩ := mul_cost b
  obtain ⟨d,hg⟩ := bounded b P.start.G
  obtain ⟨A,j,hj⟩ := local_solution b P.a.t P.w P.start.G m k (d+(m+1)*k+k)
    a P.c.t Z hw le_rfl cost
  refine ⟨⟨Z,hZ,k,d,cost,hg,A⟩,j,?_⟩
  change j.comp (A.s.comp C) = a
  rw [← RingHom.comp_assoc,hj]
  exact RingHom.ext fun r => by simp

end Deformation
end
end ConjectureE.Implicit
