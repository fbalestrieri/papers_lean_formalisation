import ConjectureE.BrauerGeometry.PicardGeneric
import ConjectureE.BrauerGeometry.PicardGraphMember
import ConjectureE.GeometricCohomology.GeometricSection

/-! # Finite Picard groups from projective graph pencils -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Picard
open Infinitesimal SheafLift SheafLift.RootTrace
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ComplexPoints
open ConjectureEGeometry.ZeroCycles ConjectureEGeometry.AuxiliaryProduct
open Hypersurface ProjectiveSpace ProjectiveSpace.Equations SmoothDimension
open Cardinal
open GeometricCohomology GeometricCohomology.Node.Cohomology GeometricCohomology.Lefschetz.Analytic
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 890000
set_option maxRecDepth 3500

variable {X Y S T V U D : Scheme.{0}} {k K : Type} [Field k] [Field K]
    {n d r : ℕ} {p : X ⟶ space k} {j : X ⟶ Proj (projGrading k n)}
    {i : D ⟶ X} {Q : Fin (r+1) → MvPolynomial (Fin (n+1)) k}

open ProjectiveGraph TopologicalSpace
theorem open_graph [Nonempty Y] [NoetherianSpace T]
    (w : V ⟶ T) [IsOpenImmersion w] [IsSchemeTheoreticallyDominant w]
    (l : Y ⟶ T) [IsOpenImmersion l] (β : T ⟶ X) [IsOpenImmersion (w ≫ β)] :
    ∃ (R : Scheme.{0}) (a : R ⟶ Y), Nonempty R ∧ IsOpenImmersion (a ≫ l ≫ β) := by
  haveI : NoetherianSpace V := w.isEmbedding.isInducing.noetherianSpace
  obtain ⟨v,y,he⟩ := (IsDominant.denseRange (f := w)).exists_mem_open
    l.isOpenMap.isOpen_range (Set.range_nonempty l)
  obtain ⟨z,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := l) (g := w) y v he
  refine ⟨_,pullback.fst l w,⟨z⟩,?_⟩
  rw [← Category.assoc,pullback.condition,Category.assoc]
  infer_instance

variable [CharZero k] [IsAlgClosed k] [IsClosedImmersion j] [IsClosedImmersion i]
    [IsProper p] [GeometricallyIntegral p] [SmoothOfRelativeDimension (r+2) p]
    (hj : j ≫ projectiveStructure k n = p) (hd : 0 < d)
    (F₀ : GeometricCohomology.Flag j p d 1 i Q) (A : ProjectiveGraph j p Q)

omit [CharZero k] in
include hj hd F₀ in
theorem integral_fibres {b : S ⟶ Proj (projGrading k r)} {l : Y ⟶ A.Z} {f : Y ⟶ S}
    (sq : IsPullback l f A.f b) [Smooth f] :
    GeometricallyIntegral f := by
  haveI := F₀.integral
  haveI := F₀.smooth
  constructor
  intro L _ t W a q h
  haveI : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) h inferInstance
  exact (A.smooth_surface hj F₀.zero F₀.homogeneous hd (h.paste_horiz sq)).2.2.integral _

include hj hd F₀ in
theorem graph_finite (hr : 0 < r) (hk : #k ≤ 𝔠)
    (h₁ : ∀ l : ℕ, l.Prime → Subsingleton (H X l 1)) (hf : SurfaceFinite) :
    Module.Finite ℤ (Pic.H X) := by
  haveI := F₀.integral
  haveI := F₀.smooth
  haveI := SmoothOfRelativeDimension.smooth 1 (i ≫ p)
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton (i ≫ p)
  haveI : SmoothOfRelativeDimension (1+r+1) p := by
    rw [show 1+r+1 = r+2 by omega]
    infer_instance
  haveI := SmoothOfRelativeDimension.smooth (r+2) p
  have hp : Variety p := ⟨inferInstance,⟨n,j,inferInstance,hj⟩,inferInstance⟩
  haveI := hp.integral _
  haveI := projectiveSpace_integral k r
  haveI := projective_dimension k r
  haveI := SmoothOfRelativeDimension.smooth r (projectiveStructure k r)
  haveI := ProjectiveSpace.proper k r
  obtain ⟨B⟩ := graph_exists (m := 1) hj F₀.zero F₀.homogeneous hd
  let U : (Proj (projGrading k r)).Opens := ⟨B.smoothBase 2,B.smoothBase_open 2⟩
  obtain ⟨t,ht⟩ := B.smoothBase_nonempty (m := 1) hj F₀.zero F₀.homogeneous hd
  haveI : Nonempty U.toScheme := ⟨⟨t,ht⟩⟩
  haveI := isIntegral_of_isOpenImmersion U.ι
  let b := U.ι ≫ projectiveStructure k r
  let l := pullback.fst B.f U.ι
  let f := pullback.snd B.f U.ι
  let sq := IsPullback.of_hasPullback B.f U.ι
  haveI := B.smoothBase_pull (a := 2) sq (fun z => z.property)
  haveI := SmoothOfRelativeDimension.smooth 2 f
  haveI := integral_fibres hj hd F₀ B sq
  haveI := DivisionTheory.Division.integral_source f
  obtain ⟨x,hx⟩ := geometric_point (i ≫ p) k
  have he : b ≫ x ≫ i ≫ p = U.ι ≫ projectiveStructure k r := by
    rw [show x ≫ i ≫ p = 𝟙 _ from hx.trans sp_id,Category.comp_id]
  obtain ⟨s,hs,hβ⟩ := B.section_through F₀.zero F₀.homogeneous x he sq
  obtain ⟨w,_,_,_,hw,_⟩ := B.graph_closure (m := 1) hj F₀.zero F₀.homogeneous hd
  haveI : IsOpenImmersion (w ≫ B.β) := by rw [hw]; infer_instance
  haveI := finite_type_noetherian (B.f ≫ projectiveStructure k r)
  obtain ⟨R,a,hR,ha⟩ := open_graph w l B.β
  apply finite_family p hp b hs hβ a hk
  intro t Z u q h
  haveI : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) h inferInstance
  exact finite_member hj hd F₀ B hr h₁ hf (h.paste_horiz sq)

theorem high_dimension (r : ℕ) [SmoothOfRelativeDimension (r+2) p]
    (hp : Variety p) (hr : 0 < r) (hk : #k ≤ 𝔠)
    (h₁ : ∀ l : ℕ, l.Prime → Subsingleton (H X l 1)) (hf : SurfaceFinite) :
    Module.Finite ℤ (Pic.H X) := by
  obtain ⟨n,j,hj',hj⟩ := hp.projective
  haveI : SmoothOfRelativeDimension (1+(r+1)) p := by
    rw [show 1+(r+1) = r+2 by omega]
    infer_instance
  obtain ⟨D,i,Q,H⟩ := GeometricCohomology.Flag.exists_flag hj (r+1) 1 le_rfl Nat.zero_lt_one
  haveI := H.closed
  exact graph_finite hj Nat.zero_lt_one H hr hk h₁ hf

end
end ConjectureE.BrauerGeometry.Picard
