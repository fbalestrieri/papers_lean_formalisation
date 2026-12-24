import Transfer.BrauerStability

/-! # Kummer decomposition on the entire ordered power -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.SymmetricTrace
open Infinitesimal SheafLift SheafLift.RootTrace
open BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {k L ι : Type} [Field k] [Field L] {X V T U Y Z : Scheme.{0}}
    {p : X ⟶ space k} {s : T ⟶ space k} {π : ι → (T ⟶ X)}
    {n m d : ℕ}

open ProjectiveSpace ComplexPoints Topology TopologicalSpace
open GeometricCohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic
open GeometricCohomology.Node.Cohomology (Singular restrict restrict_comp restrict_id)

/-- Over an algebraically closed field with an embedding into ℂ, every
degree-two Kummer class on a product is a sum of classes on the factors
when first Kummer cohomology vanishes. We use the entire product here
so that restriction to an axis is defined even on the diagonals. -/
theorem full_product [Fintype ι] [IsAlgClosed k] [CharZero k]
    (e : k →+* ℂ) (h : Product p s π) (hs : Variety s) (hp : Variety p)
    (hn : 0 < n) (hz : Subsingleton (H X n 1)) (v : H T n 2) :
    ∃ a : ι → H X n 2, ∑ i, rootsPullback (π i) n 2 (a i) = v := by
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI := hp.smooth
  haveI := hp.proper p
  haveI := hs.smooth
  haveI := hs.proper s
  have hq := variety_extension p hp (spec e)
  have ht := variety_extension s hs (spec e)
  haveI := hq.integral _
  haveI := hq.smooth
  haveI := ht.integral _
  haveI := ht.smooth
  haveI : PathConnectedSpace (pointsAt e p) := Connected.path_connected (cc e p)
  haveI : PathConnectedSpace (pointsAt e s) := Connected.path_connected (cc e s)
  obtain ⟨m,hm⟩ := SmoothDimension.global_dimension (cc e s)
  haveI : StronglyLocallyContractibleSpace (pointsAt e s) := Connected.smooth_contractible _ m
  let a := (h.coordinates_homeo e hs hp).homeomorph _
  haveI : PathConnectedSpace (ι → pointsAt e p) := a.surjective.pathConnectedSpace a.continuous
  haveI : StronglyLocallyContractibleSpace (ι → pointsAt e p) :=
    a.symm.isOpenEmbedding.stronglyLocallyContractibleSpace
  let u : Topological.power ι (pointsAt e p) ⟶ pointsAt e s := TopCat.ofHom ⟨a.symm,a.symm.continuous⟩
  have hu : h.coordinates e ≫ u = 𝟙 _ := TopCat.ext fun x => a.symm_apply_apply x
  have hv : Subsingleton (Singular (pointsAt e p) (ZMod n) 1) :=
    (betti_iso e p (n := n) (by decide : 0 < 1) (by decide)).2.subsingleton
  obtain ⟨b,hb⟩ := (Topological.sum_bijective (ι := ι) hv (by decide : 0 < 2) le_rfl).2
    (restrict u (ZMod n) 2 (betti e s n 2 v))
  choose c hc using fun i => (betti_iso e p (n := n) (by decide : 0 < 2) le_rfl).2 (b i)
  refine ⟨c,(betti_iso e s (n := n) (by decide : 0 < 2) le_rfl).1 ?_⟩
  have he := congrArg (restrict (h.coordinates e) (ZMod n) 2) hb
  dsimp only at he
  rw [map_sum,← restrict_comp,hu,restrict_id] at he
  rw [map_sum,← he]
  apply Finset.sum_congr rfl
  intro i _
  rw [betti_pull e (π i) (h.over i),hc,← restrict_comp]
  rfl

/-- The pullback to an axis is exactly the corresponding component. -/
theorem axis_component [Fintype ι] [DecidableEq ι] [IsAlgClosed k]
    (h : Product p s π) (x : space k ⟶ X) (hx : x ≫ p = 𝟙 _)
    (i : ι) (a : ι → H X n 2) :
    rootsPullback (h.axis hx i) n 2 (∑ j, rootsPullback (π j) n 2 (a j)) = a i := by
  rw [map_sum,Finset.sum_eq_single i]
  · rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,h.axis_proj,if_pos rfl,
      rootsPullback_id,AddMonoidHom.id_apply]
  · intro j _ hj
    have hz : rootsPullback x n 2 (a j) = 0 := (Brauer.higher_cohomology_zero k _ 1).elim _ _
    rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,h.axis_proj,if_neg hj,
      rootsPullback_comp,AddMonoidHom.comp_apply,hz,map_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

open BrauerGeometry.Trace BrauerGeometry.Trace.Configuration

variable {v : V ⟶ space k} [Nonempty (Fin m)] (D : Symmetric.Ordered p v (Fin m))

/-- The same decomposition on the geometric power underlying an ordered
configuration system. -/
theorem geometric_product [NumberField k] (hp : Variety p) (hz : FirstZeros p) (hn : 0 < n)
    (b : H (geometricSpace D.b) n 2) :
    ∃ a : Fin m → H (geometricSpace p) n 2,
      ∑ i, rootsPullback ((geo D).π i) n 2 (a i) = b := by
  let Ω := AlgebraicClosure k
  let u := fieldExtensionMap (K := k) Ω
  let e := (IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).toRingHom
  have h : Variety (geometricStructure p) := variety_extension p hp u
  have h' : Variety (geo D).b :=
    variety_extension D.b (ordered_variety D.product hp
      ((Nat.zero_le _).trans_lt (Classical.arbitrary (Fin m)).isLt)) u
  exact full_product e (geo D).product h' h hn (hz n hn) b

variable [Algebra k L] (x : space L ⟶ X) (hx : x ≫ p = fieldExtensionMap L)

/-- Vary coordinate i over the extension field and hold the others at x. -/
def closedAxis (i : Fin m) : scalarExtension L p ⟶ D.P :=
  D.product.lift (extensionProjection L p ≫ p)
    (fun j => if j = i then extensionProjection L p else extensionStructure L p ≫ x) (by
      intro j
      dsimp only
      split
      · rfl
      rw [Category.assoc,hx]
      exact pullback.condition.symm)

omit [Nonempty (Fin m)] in
theorem closedAxis_over (i : Fin m) :
    closedAxis D x hx i ≫ D.b = extensionProjection L p ≫ p := D.product.lift_over ..

omit [Nonempty (Fin m)] in
theorem closedAxis_proj (i j : Fin m) :
    closedAxis D x hx i ≫ D.π j =
      if j = i then extensionProjection L p else extensionStructure L p ≫ x :=
  D.product.lift_proj ..

/-- Every embedding gives a geometric axis through the conjugate point. -/
theorem geometric_axis (i : Fin m) (a : L →ₐ[k] AlgebraicClosure k) :
    ∃ (y : space (AlgebraicClosure k) ⟶ geometricSpace p)
      (hy : y ≫ geometricStructure p = 𝟙 _),
      scalarMap p a ≫ closedAxis D x hx i =
        (geo D).product.axis hy i ≫ geometricProjection D.b := by
  let Ω := AlgebraicClosure k
  have he : (spec a.toRingHom ≫ x) ≫ p = 𝟙 _ ≫ fieldExtensionMap (K := k) Ω := by
    rw [Category.assoc,hx,spec_over,Category.id_comp]
  let y := (geoSquare p).lift _ _ he
  have hy : y ≫ geometricStructure p = 𝟙 _ := (geoSquare p).lift_snd ..
  have hxy : y ≫ geometricProjection p = spec a.toRingHom ≫ x := (geoSquare p).lift_fst ..
  let u := (geo D).product.axis hy i
  have hu : u ≫ geometricStructure D.b = geometricStructure p := (geo D).product.axis_over ..
  refine ⟨y,hy,D.product.ext ?_ ?_⟩
  · rw [Category.assoc,closedAxis_over,← Category.assoc,scalarMap_fst,Category.assoc,
      (geoSquare D.b).w,← Category.assoc,hu]
    exact (geoSquare p).w
  intro j
  have hπ : (geo D).π j ≫ geometricProjection p = geometricProjection D.b ≫ D.π j :=
    Symmetric.Ordered.Change.proj (D := D) (geoSquare p) (geoSquare v) (geoSquare (D.j ≫ D.b))
      (geoSquare D.b) j
  rw [Category.assoc,closedAxis_proj,Category.assoc,← hπ,← Category.assoc,
    (geo D).product.axis_proj]
  split
  · rw [scalarMap_fst,Category.id_comp]
  rw [← Category.assoc,scalarMap_snd,Category.assoc,Category.assoc,hxy]

/-- The pullback at a closed axis has the same geometric class at all
embeddings of its residue field. This holds separately at every modulus. -/
theorem axis_unchanged [NumberField k] (hp : Variety p) (hz : FirstZeros p)
    (i : Fin m) (hn : 0 < n) (u : H D.P n 2)
    (a b : L →ₐ[k] AlgebraicClosure k) :
    rootsPullback (scalarMap p a) n 2 (rootsPullback (closedAxis D x hx i) n 2 u) =
      rootsPullback (scalarMap p b) n 2 (rootsPullback (closedAxis D x hx i) n 2 u) := by
  obtain ⟨t,ht⟩ := geometric_product D hp hz hn (rootsPullback (geometricProjection D.b) n 2 u)
  have he (c : L →ₐ[k] AlgebraicClosure k) :
      rootsPullback (scalarMap p c) n 2 (rootsPullback (closedAxis D x hx i) n 2 u) = t i := by
    obtain ⟨y,hy,H⟩ := geometric_axis D x hx i c
    rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,H,rootsPullback_comp,
      AddMonoidHom.comp_apply]
    exact (congrArg (rootsPullback ((geo D).product.axis hy i) n 2) ht.symm).trans
      (axis_component (geo D).product y hy i t)
  exact (he a).trans (he b).symm

end
end ConjectureE.Transfer.SymmetricTrace
