import ConjectureE.SymmetricModels.Configuration

/-! # Affine ratio equations for projective permutation quotients -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Quotient
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal SheafLift
open AffineSymmetricPower ProjectiveQuotient SymmetricPowerCharts ProjectiveSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ ι : Type} [Field k] {X V T U Y Z S : Scheme.{0}} {m : ℕ}
    [Fintype ι] [DecidableEq ι] (p : X ⟶ space k)
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))

section Ratios
variable {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (H : Set (Equiv.Perm ι))

theorem denom_restrict (f : A →ₐ[k] B) (a : A) :
    fixedMap H f (fixedDenom H a) = fixedDenom H (f a) := by
  apply Subtype.ext
  change tensorMap f (∏ j, coord k A ι j a) = ∏ j, coord k B ι j (f a)
  simp only [map_prod,tensorMap_coord]

theorem denom_mul (a b : A) :
    fixedDenom (k := k) H (a * b) = fixedDenom H a * fixedDenom H b := by
  apply Subtype.ext
  change (∏ j, coord k A ι j (a*b)) = (∏ j, coord k A ι j a) * (∏ j, coord k A ι j b)
  simp only [map_mul,Finset.prod_mul_distrib]

theorem denom_one : fixedDenom (k := k) H (1 : A) = 1 := by
  apply Subtype.ext
  change (∏ j, coord k A ι j 1) = 1
  simp only [map_one,Finset.prod_const_one]

end Ratios

variable (H : Set (Equiv.Perm ι))

def rings : ChartRings (ProjectiveChart i) where
  ring U := .of (fixedChart k (sections p U) H)
  res h := (fixedMap H (restriction p h)).toRingHom
  res_id U := by
    rw [restriction_id, fixedMap_id]
    rfl
  res_comp a c := by
    rw [restriction_comp p a c, fixedMap_comp]
    rfl

variable {i} {I : Type}

def equations (L : Equations (projectiveRings i) I) :
    Equations (rings p i H) I where
  U := L.U
  s j l := fixedDenom (k := k) (A := sections p (L.U j)) H (L.s j l)
  diag j := by rw [L.diag]; exact denom_one H
  cocycle j l a V hj hl := by
    change fixedMap H (restriction p hj) (fixedDenom H (L.s j l)) *
      fixedMap H (restriction p hl) (fixedDenom H (L.s l a)) =
      fixedMap H (restriction p hj) (fixedDenom H (L.s j a))
    rw [denom_restrict,denom_restrict,denom_restrict,← denom_mul]
    exact congrArg (fixedDenom (k := k) (A := sections p V) H) (L.cocycle j l a hj hl)
  loc j l V hj := by
    let a : sections p (L.U j) := L.s j l
    change @IsLocalization.Away _ _
      (fixedMap H (restriction p hj) (fixedDenom H a))
      (fixedChart k (sections p (V ⊓ L.U l)) H) _
      (fixedMap H (restriction p (inf_le_left : V ⊓ L.U l ≤ V))).toRingHom.toAlgebra
    rw [denom_restrict]
    exact fixedMap_localization H (restriction p (inf_le_left : V ⊓ L.U l ≤ V))
      (restriction p hj a) (L.loc j l hj)

variable [IsClosedImmersion i]

theorem inclusion_natural {V U : ProjectiveChart i} (h : V ≤ U) :
    chartMap p H h ≫ chartInclusion p H U = chartInclusion p H V :=
  colimit.w (diagram p H) (homOfLE h)

theorem inclusion_overlap (U V : ProjectiveChart i) :
    Set.range (chartInclusion p H U) ∩ Set.range (chartInclusion p H V) ⊆
      Set.range (chartInclusion p H (U ⊓ V)) := by
  rintro _ ⟨⟨x,rfl⟩,y,hy⟩
  obtain ⟨W,a,c,z,hz,_⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram p H)).mp hy.symm
  let h := le_inf (leOfHom a) (leOfHom c)
  refine ⟨chartMap p H h z, ?_⟩
  have eq := (inclusion_natural p H h).trans (inclusion_natural p H (leOfHom a)).symm
  exact (congrArg (fun m : chartObj p H W ⟶ globalQuotient p H (i := i) => m z) eq).trans
    (congrArg (chartInclusion p H U) hz)

def atlas : Atlas (quotientStructure p (i := i) H) (rings p i H) where
  inc := chartInclusion p H
  isOpen U := chartInclusion_open p H U
  restrict _ := inclusion_natural p H _
  overlap := inclusion_overlap p H
  c U := algebraMap k (fixedChart k (sections p U) H)
  «over» U := chart_structure p H U

end
end ConjectureE.BrauerGeometry.Quotient
