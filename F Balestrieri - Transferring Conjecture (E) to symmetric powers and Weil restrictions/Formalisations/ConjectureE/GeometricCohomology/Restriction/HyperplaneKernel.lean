import ConjectureE.GeometricCohomology.Restriction.PolynomialCut
import ConjectureE.GeometricCohomology.Restriction.TransverseCut

/-! # Analytic and polynomial hyperplane estimates -/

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
variable (hj : j ≫ projectiveStructure ℂ n = p) {l t : Fin (n+1)} {k : ℕ}

variable {hj} [SmoothOfRelativeDimension (m+1) p] [IsClosedImmersion i]
    [SmoothOfRelativeDimension m (i ≫ p)] (H : Cut i j p F) (hF : F.IsHomogeneous 1)

include H m

theorem cancel_value {x : Pt p} (hx : x ∈ patch hj l) {f g : Pt p → ℂ}
    (hf : HolAt (arcs p) f x) (hg : HolAt (arcs p) g x)
    (he : ∀ᶠ y in 𝓝 x, value hj l F y * f y = value hj l F y * g y) : f x = g x := by
  have hn := fresh_of_coordinate (value_hol hj l F x hx) (cut_coordinate (m := m) H hx)
  exact tendsto_nhds_unique_of_frequently_eq hf.cont hg.cont
    ((hn.and_eventually he).mono fun _ h => mul_left_cancel₀ h.1 h.2)

theorem multiply_injective (d : ℕ) :
    Function.Injective (multiply (polySection hj hF) d) := by
  intro s t e
  refine Line.section_ext fun a x hx => cancel_value (m := m) H hx (s.2.1 a _ hx)
    (t.2.1 a _ hx) ?_
  filter_upwards [(patch_open hj _).mem_nhds hx] with y hy
  rw [mul_comm,mul_comm _ (t.val _ _),← polySection_apply hF hy,
    ← multiply_apply,← multiply_apply,e]

theorem multiplyPoly_injective (d : ℕ) :
    Function.Injective (multiplyPoly (polySection_mem hj hF) d) :=
  fun _ _ h => Subtype.ext (multiply_injective (m := m) H hF d
    (congrArg (fun z : polynomial hj (d+1) => z.val) h))

theorem cut_kernel (t : LocalSections hj (d+1)) (h : cutSection hj i (d+1) t = 0) :
    t ∈ LinearMap.range (multiply (polySection hj hF) d) := by
  have Z (a : Idx) (x : Pt p) (hx : x ∈ patch hj a) (hz : value hj a F x = 0) :
      t.val a x = 0 := by
    obtain ⟨y,rfl⟩ := (value_cut H hx).mp hz
    rw [← cutSection_apply hj i t a y,h]
    rfl
  choose s hs he using fun a => divide_on (patch_open hj a) (value_hol hj a F)
    (fun _ hx => cut_coordinate (m := m) H hx) (t.2.1 a) (Z a)
  have hc a b x (ha : x ∈ patch hj a) (hb : x ∈ patch hj b) :
      s a x = ratio hj a b x ^ d * s b x := by
    refine cancel_value (m := m) H ha (hs a _ ha)
      (((ratio_hol hj a b x ha).pow d).mul (hs b _ hb)) ?_
    filter_upwards [(patch_open hj a).mem_nhds ha,(patch_open hj b).mem_nhds hb] with y ia ib
    rw [← he _ _ ia,t.2.2.2 a b y ia ib,he b _ ib,value_scale ia ib hF,pow_one]
    change ratio hj a b y ^ (d+1) * _ = _
    rw [pow_succ]
    ring
  let r := (twisting hj d).makeSection s hs hc
  refine ⟨r,Line.section_ext fun a x hx => ?_⟩
  have hr : r.val a x = s a x := Set.indicator_of_mem hx _
  rw [multiply_apply,polySection_apply hF hx,he _ _ hx,hr,mul_comm]
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
