import ConjectureE.GeometricCohomology.Restriction.SectionRank
import ConjectureE.GeometricCohomology.Restriction.Interpolation
import ConjectureE.GeometricCohomology.Restriction.HighTwists

/-! # Algebraicity of holomorphic homogeneous sections by a dimension count -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

open Cartan CategoryTheory.Limits ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
  {i : Y ⟶ X} {F : MvPolynomial (Fin (n+1)) ℂ} {ι : Type}

local notation "Idx" => Fin (n+1)
local notation "Poly" => MvPolynomial Idx ℂ
variable (hj : j ≫ projectiveStructure ℂ n = p) {l t : Fin (n+1)} {k : ℕ}

open Module LinearMap
theorem excess_pos (m k : ℕ) [SmoothOfRelativeDimension m p]
    [IsClosedImmersion j] [IsProper p] [Nonempty X] :
    ∀ᶠ d : ℕ in atTop, 0 < excess hj k d := by
  induction m generalizing X with
  | zero =>
    haveI : CompactSpace (Pt p) := compact j hj
    haveI := SmoothOfRelativeDimension.smooth 0 p
    haveI := discrete_zero p
    haveI : Finite (Pt p) := finite_of_compact_of_discrete
    haveI : Fintype (Pt p) := Fintype.ofFinite _
    obtain ⟨x,hx,_⟩ := Jet.point_in p isOpen_univ.isLocallyClosed Set.univ_nonempty
    haveI : Nonempty (Pt p) := ⟨⟨x,hx⟩⟩
    filter_upwards [eventually_ge_atTop (Fintype.card (Pt p))] with d hd
    have h (e : ℕ) (he : d ≤ e) : polyRank hj e = analyticRank hj e := by
      have ht : polynomial hj e = ⊤ := eq_top_iff.mpr fun s _ => interpolate (hd.trans he) s
      unfold polyRank analyticRank
      rw [ht,finrank_top]
    haveI := finite_rank (m := 0) hj d
    haveI := Twist.nonzero_discrete (twisting hj d)
    have hpos : 0 < analyticRank hj d := Module.finrank_pos
    unfold excess
    rw [h d le_rfl,h (d+k) (by omega)]
    omega
  | succ m ih =>
    obtain ⟨F,Y,i,hi,H,hF,hs,hn⟩ := hyperplane (m := m) hj
    obtain ⟨l,hl⟩ := eventually_atTop.1 (ih (overCut hj i))
    have he (r : ℕ) : excess hj k l + r ≤ excess hj k (l + r) := by
      induction r with
      | zero => simp
      | succ r ih =>
        have h₁ := excess_step (m := m) H hF hj k (l+r)
        have h₂ := hl (l+r+1) (by omega)
        rw [← Nat.add_assoc]
        omega
    refine eventually_atTop.2 ⟨l + ((excess hj k l).natAbs + 1),?_⟩
    intro d hd
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ d by omega)
    have := he r
    omega

theorem dependent {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] [Module.Finite ℂ U] [Module.Finite ℂ V]
    (W : Submodule ℂ V) (f : U →ₗ[ℂ] V)
    (h : finrank ℂ V < finrank ℂ U + finrank ℂ W) :
    ∃ x : U, x ≠ 0 ∧ f x ∈ W := by
  let g : U × W →ₗ[ℂ] V := f.comp (LinearMap.fst _ _ _) - W.subtype.comp (LinearMap.snd _ _ _)
  have he : ker g ≠ ⊥ := by
    intro he
    have := finrank_le_finrank_of_injective (ker_eq_bot.mp he)
    rw [finrank_prod] at this
    exact h.not_ge this
  obtain ⟨⟨x,y⟩,hxy,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  have hy : f x = y.val := sub_eq_zero.mp (show f x - y.val = 0 from hxy)
  refine ⟨x,?_,hy.symm ▸ y.property⟩
  rintro rfl
  exact hne (Prod.ext rfl (Subtype.ext (hy.symm.trans (map_zero f))))

theorem algebraic (m : ℕ) [SmoothOfRelativeDimension m p]
    [IsClosedImmersion j] [IsProper p] [Nonempty X] (s : LocalSections hj k) :
    ∃ (d : ℕ) (P Q : Poly), P.IsHomogeneous d ∧ Q.IsHomogeneous (d+k) ∧
      (∃ a x, x ∈ patch hj a ∧ value hj a P x ≠ 0) ∧
      ∀ a x, x ∈ patch hj a → value hj a P x * s.val a x = value hj a Q x := by
  obtain ⟨d,h⟩ := (excess_pos hj m k).exists
  haveI := finite_rank (m := m) hj d
  haveI := finite_rank (m := m) hj (d+k)
  have hh : analyticRank hj (d+k) < polyRank hj d + polyRank hj (d+k) := by
    unfold excess at h
    omega
  let u : polynomial hj d →ₗ[ℂ] LocalSections hj (d+k) :=
    (multiply s d).comp (polynomial hj d).subtype
  unfold analyticRank polyRank at hh
  obtain ⟨t,ht,hu⟩ := dependent (U := polynomial hj d) (V := LocalSections hj (d+k))
    (polynomial hj (d+k)) u hh
  obtain ⟨P,hP,h₁⟩ := t.property
  obtain ⟨Q,hQ,h₂⟩ := hu
  refine ⟨d,P,Q,hP,hQ,?_,fun a x hx => ?_⟩
  · by_contra! hz
    exact ht (Subtype.ext (Line.section_ext fun a x hx => (h₁ _ _ hx).trans (hz a x hx)))
  rw [← h₁ a x hx]
  exact h₂ a x hx
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
