import Transfer.BrauerPicard

/-! # Injectivity on the Brauer quotient by a Kummer trace

If a Brauer class becomes constant over L, its geometric Kummer class
is the boundary of a line bundle defined over L. At a larger modulus,
the sum over all embeddings of L gives an arithmetic class with that
geometric image and with trivial Brauer image.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer
open SheafLift SheafLift.Third SheafLift.RootTrace Infinitesimal Brauer
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {k L : Type} [Field k] [Field L] [Algebra k L] {X : Scheme.{0}} (p : X ⟶ space k) {n : ℕ}

attribute [local instance] Weil.projection_lfp
local notation "G" => multiplicativeGroup
variable [NumberField k] [Module.Finite k L] {M : Level k}

private theorem boundary_sum [Epi (n • 𝟙 (G X))] (d : ℕ) (u : Pic.H X) :
    d • Pic.boundary n u = Pic.boundary n (d • u) :=
  (map_nsmul ((Pic.power_exact (X := X) n).extClass.postcomp (integers X)
    (show 1+1=2 from rfl)) d u).symm

/-- A line bundle whose Kummer boundaries over the geometric fibre
agree at all conjugate embeddings. The line bundle itself need not
be assumed to descend. -/
def StableBoundary (a : L →ₐ[k] AlgebraicClosure k) (t : Pic.H (scalarExtension L p)) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ [Epi (m • 𝟙 (G (scalarExtension L p)))]
    (b : L →ₐ[k] AlgebraicClosure k),
    rootsPullback (scalarMap p b) m 2 (Pic.boundary m t) =
      rootsPullback (scalarMap p a) m 2 (Pic.boundary m t)

theorem stableBoundary_of_disjoint (hM : PicardStage p M) (disj : IsField (M ⊗[k] L))
    (a : L →ₐ[k] AlgebraicClosure k) (t : Pic.H (scalarExtension L p)) :
    StableBoundary p a t := by
  intro m hm _ b
  haveI := power_epi (geometricStructure p) hm
  rw [Pic.boundary_natural,Pic.boundary_natural,conjugate_picard p hM disj a b t]

/-- Tracing a boundary at the enlarged modulus yields the coefficient
increase of the original geometric class. -/
theorem trace_stable_boundary (hn : 0 < n) [Epi (n • 𝟙 (G (scalarExtension L p)))]
    (a : L →ₐ[k] AlgebraicClosure k) (t : Pic.H (scalarExtension L p)) (st : StableBoundary p a t) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (h : n ∣ m) (z : H X m 2), kummerMap X m 2 z = 0 ∧
      geomRestriction p m z = increase h (rootsPullback (scalarMap p a) n 2 (Pic.boundary n t)) := by
  letI : NumberField L := NumberField.of_module_finite k L
  letI := Fintype.ofFinite (L →ₐ[k] AlgebraicClosure k)
  let d := Fintype.card (L →ₐ[k] AlgebraicClosure k)
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨a⟩
  have hm := Nat.mul_pos hn hd
  haveI := power_epi (extensionStructure L p) hm
  haveI := power_epi (geometricStructure p) hn
  haveI := power_epi (geometricStructure p) hm
  let v := Pic.boundary (n*d) t
  refine ⟨n*d,hm,dvd_mul_right _ _,tr (extensionProjection L p) _ 2 v,?_,?_⟩
  · have hz : kummerMap _ _ 2 v = 0 :=
      congrArg Subtype.val (LowDegree.boundary_brauer hm t)
    rw [tr_kummer,hz,map_zero]
  change rootsPullback (extensionProjection (AlgebraicClosure k) p) _ 2 _ = _
  rw [Weil.split_transfer,Pic.boundary_natural,LowDegree.increase_boundary,← boundary_sum]
  have he (b : L →ₐ[k] AlgebraicClosure k) :
      rootsPullback (Weil.pointAt p b) (n*d) 2 v =
        Pic.boundary (n*d) (cohomologicalPullback (scalarMap p a) 1 t) := by
    change rootsPullback (scalarMap p b) _ 2 (Pic.boundary _ t) = _
    rw [st _ hm b,Pic.boundary_natural]
  simp only [he,Finset.sum_const,Finset.card_univ,d]

/-- Equality of geometric Kummer classes modulo a traced boundary
forces the arithmetic Brauer class to be constant. -/
theorem constant_of_stable_boundary (hp : Variety p)
    (hv : ∀ l : ℕ, 0 < l → FirstZero p l)
    (hn : 0 < n) [Epi (n • 𝟙 (G (scalarExtension L p)))]
    (a : L →ₐ[k] AlgebraicClosure k) (t : Pic.H (scalarExtension L p))
    (st : StableBoundary p a t) (v : H X n 2)
    (he : geomRestriction p n v = rootsPullback (scalarMap p a) n 2 (Pic.boundary n t)) :
    modConstants p (kummerBrauer X n hn v) = 0 := by
  haveI := hp.proper p
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  obtain ⟨m,hm,h,z,hz,hg⟩ := trace_stable_boundary p hn a t st
  have hk : increase h v - z ∈ (geomRestriction p m).ker := by
    rw [AddMonoidHom.mem_ker,map_sub,hg,← he]
    exact sub_eq_zero.mpr (increase_pull _ h v)
  obtain ⟨u,hu⟩ := geometric_kernel hm (hv m hm) hk
  have hzero : kummerBrauer X m hm z = 0 := Subtype.ext hz
  have hc : modConstants p (kummerBrauer X m hm (increase h v - z)) = 0 := by
    rw [← hu,← kummerBrauer_natural]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  rwa [map_sub,hzero,sub_zero,increase_brauer h hn hm] at hc

theorem constant_of_boundary_of_finite [Finite (ModuloConstants p)] (hp : Variety p)
    (hM : PicardStage p M) (disj : IsField (M ⊗[k] L))
    (hn : 0 < n) [Epi (n • 𝟙 (G (scalarExtension L p)))]
    (a : L →ₐ[k] AlgebraicClosure k) (t : Pic.H (scalarExtension L p)) (v : H X n 2)
    (he : geomRestriction p n v = rootsPullback (scalarMap p a) n 2 (Pic.boundary n t)) :
    modConstants p (kummerBrauer X n hn v) = 0 := by
  haveI := hp.proper p
  exact constant_of_stable_boundary p hp (first_of_picard hp (picard_of_finite hp))
    hn a t (stableBoundary_of_disjoint p hM disj a t) v he

end
end ConjectureE.Transfer
