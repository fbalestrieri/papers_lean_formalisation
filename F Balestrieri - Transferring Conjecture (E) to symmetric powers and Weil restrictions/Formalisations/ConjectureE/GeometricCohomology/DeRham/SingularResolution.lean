import ConjectureE.GeometricCohomology.DeRham.CochainGerms
import ConjectureE.GeometricCohomology.DeRham.FineCochains
import ConjectureE.GeometricCohomology.SingularResolution

/-! # The interpolating resolution furnished by singular cochains -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
namespace Local

variable {X Y Z : TopCat.{0}} {x y : X}

open Lefschetz.Support Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial
variable {n m : ℕ}

open SingularSheaf
variable {U V : Opens X}

theorem cochain_interpolate [MetrizableSpace X] (n : ℕ) :
    Interpolates (cochains X n) := by
  intro M hm he
  let S : Set X := {x | (M x).Nonempty}
  choose c hc using fun x (hx : x ∈ S) => (show (M x).Nonempty from hx)
  let v := fun x (hx : x ∈ S) => stalk x n (c x hx)
  have hl (x : X) (hx : x ∈ S) :
      ∃ (V : Opens X) (_ : x ∈ V) (i : (V : Set X) ⊆ S)
        (s : Extension.sections (sheaf X ℝ n) V),
        ∀ y (hy : y ∈ V), Extension.germ (sheaf X ℝ n) hy s = v y (i hy) := by
    obtain ⟨U,hU,oU,hx'⟩ := eventually_nhds_iff.mp (hm x _ (hc x hx))
    let i : U ⊆ S := fun y hy => ⟨_,hU y hy⟩
    let V : Opens X := ⟨U,oU⟩
    refine ⟨V,hx',i,sectionMap V ℝ n (localize V n (c x hx)),fun y hy => ?_⟩
    exact (stalk_localize hy (c x hx)).trans ((stalk_eq _ _).mp
      (he y _ _ (hU y hy) (hc y (i hy))))
  obtain ⟨b,hb⟩ := interpolate_germs X ℝ n S v hl
  obtain ⟨u,rfl⟩ := localize_surjective ⊤ n b
  refine ⟨u,fun x a ha => (stalk_eq _ _).mpr ?_⟩
  have hx : x ∈ S := ⟨a,ha⟩
  exact (hb x hx).trans ((stalk_eq _ _).mp (he x _ _ (hc x hx) ha))

def unitC (X : TopCat.{0}) : ℝ →ₗ[ℝ] SC X ℝ 0 :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (Cup.one X ℝ)

theorem stalk_unit (x : X) (c : ℝ) :
    stalk x 0 (unitC X c) = fullGerm x ℝ 0 (constCochain ⊤ ℝ c) := by
  apply congrArg (fullGerm x ℝ 0)
  change cut _ ℝ 0 (c • Cup.one X ℝ) = _
  rw [map_smul,Cup.cut_one]
  apply simplex_ext (P := Sing (space ((⊤ : Opens X) : Set X)))
  intro σ
  refine Eq.trans ?_ (const_apply (V := (⊤ : Opens X)) c σ).symm
  rw [LinearMap.smul_apply]
  exact (congrArg (fun y : ℝ => c * y) (Cup.one_val σ)).trans (mul_one c)

theorem cochain_mono (x : X) (c : ℝ) (h : unitC X c ∈ (cochains X 0).van x) : c = 0 := by
  apply full_injective x ℝ
  dsimp only
  rw [← stalk_unit,← stalk_unit,map_zero,map_zero]
  exact (stalk_zero _).mp h

theorem cochain_initial (h : LocallyContractibleSpace X)
    (u : SC X ℝ 0) (hu : deriv u ∈ (cochains X 1).van x) :
    ∃ c, At (A := cochains X 0) x u (unitC X c) := by
  obtain ⟨v,hv⟩ := aug_stalk_exact h (stalk x 0 u)
    ((stalk_d x u).trans ((stalk_zero _).mp hu))
  obtain ⟨c,rfl⟩ := (scalar_bijective x ℝ).surjective v
  refine ⟨c,(stalk_eq _ _).mpr ?_⟩
  rw [stalk_unit,← aug_scalar,hv]

theorem cochain_lift (h : LocallyContractibleSpace X)
    (u : SC X ℝ (n+1)) (hu : deriv u ∈ (cochains X (n+2)).van x) :
    ∃ v, At (A := cochains X (n+1)) x u (deriv v) := by
  obtain ⟨v,hv⟩ := positive_stalk_exact h (stalk x _ u)
    ((stalk_d x u).trans ((stalk_zero _).mp hu))
  obtain ⟨w,rfl⟩ := stalk_surjective x _ v
  exact ⟨w,(stalk_eq _ _).mpr (hv.symm.trans (stalk_d x w))⟩

def singular [CompactSpace X] [T2Space X] (h : LocallyContractibleSpace X) :
    Resolution X where
  term := cochains X
  d n := Cohomology.d (chains X) ℝ n (n+1)
  unit := unitC X
  fine := cochains_fine X
  pres := cochain_local X
  sq _ u := Cohomology.d_d u _ _
  unit_closed c := by
    change Cohomology.d (chains X) ℝ 0 1 (c • Cup.one X ℝ) = 0
    rw [map_smul,show Cohomology.d (chains X) ℝ 0 1 (Cup.one X ℝ) = 0 from
      Cup.one_closed X ℝ,smul_zero]
  mono := cochain_mono
  initial _ := cochain_initial h
  lift _ _ := cochain_lift h

end Local
end DeRham

end
end ConjectureE.GeometricCohomology
