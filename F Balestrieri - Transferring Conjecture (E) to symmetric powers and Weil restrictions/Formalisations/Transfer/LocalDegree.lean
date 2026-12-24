import Transfer.Completion
import ConjectureE.BrauerGeometry.TraceStableExtension
import ConjectureE.Core.DimensionZero
import ConjectureE.SymmetricModels.SimpleGeometric
import ConjectureE.Adelic.DiagramOverField
import ConjectureE.GeometricModels.DegreeFromModels

/-!
# Lemma 2.1(ii) from torsion-freeness of the geometric Picard group

Vanishing of the first geometric Kummer groups makes a smooth projective model
of the symmetric square geometrically simply connected. Failure of
injectivity of degree modulo a prime at infinitely many places would
produce an obstruction sequence on that model.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer
open ZeroCycle Adelic GeometricModels Ultra Symmetric Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] [NumberField k] {X V Y : Scheme.{0}}
    {p : X ⟶ space k} [IsProper p] {s : V ⟶ space k}

/-- Torsion-freeness of the geometric Picard group gives the vanishing
of first Kummer cohomology used in the ordered cover argument. -/
theorem first_of_picard (hp : Variety p)
    (ht : ∀ n : ℕ, 0 < n → ∀ x : Pic.H (geometricSpace p), n • x = 0 → x = 0) :
    FirstVanishes (geometricSpace p) := by
  intro n hn
  haveI := hp.geometricallyIntegral
  haveI : IsIntegral (geometricSpace p) :=
    GeometricallyIntegral.geometrically_isIntegral (f := p)
      (ConjectureEGeometry.ZeroCycles.fieldExtensionMap (AlgebraicClosure k)) _ _
      (IsPullback.of_hasPullback ..)
  haveI : IsProper (geometricStructure p) :=
    inferInstanceAs (IsProper (pullback.snd p (ConjectureEGeometry.ZeroCycles.fieldExtensionMap
      (AlgebraicClosure k))))
  haveI := power_epi (geometricStructure p) hn
  have hz (x : Sheaf.H.{0} (ConjectureEGeometry.KummerSequence.rootsOfUnity
      (geometricSpace p) n) 1) : x = 0 :=
    kummer_one_kernel (geometricStructure p) hn x
      (ht n hn _ ((kummer_image_iff _ n 1 _).mp ⟨x,rfl⟩))
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- Base change of the symmetric configuration, using first vanishing
directly in place of finiteness over auxiliary fields. -/
theorem square_simply_connected (hp : Variety p) (hz : FirstVanishes (geometricSpace p))
    (E : Ordered p s (Fin 2)) [Nonempty V] (o : V ⟶ Y) [IsOpenImmersion o]
    (r : Y ⟶ space k) (hr : Variety r) (ho : o ≫ r = s) :
    GeometricallySimplyConnected r := by
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  haveI := hr.smooth
  haveI := hr.geometricallyIntegral
  haveI := hr.proper r
  let L := AlgebraicClosure k
  let u := spec (algebraMap k L)
  haveI : Surjective u := ⟨fun _ => ⟨IsLocalRing.closedPoint L,Subsingleton.elim ..⟩⟩
  haveI : Nonempty (pullback s u : Scheme.{0}) :=
    ⟨((pullback.fst s u).surjective (Classical.arbitrary V)).choose⟩
  let C := IsPullback.of_hasPullback s u
  let E' := Ordered.Change.model (D := E) (IsPullback.of_hasPullback p u) C
    (IsPullback.of_hasPullback (E.j ≫ E.b) u) (IsPullback.of_hasPullback E.b u)
  let o' := pullback.lift (pullback.fst s u ≫ o) (pullback.snd s u)
    (show (pullback.fst s u ≫ o) ≫ r = pullback.snd s u ≫ u
      by rw [Category.assoc,ho,pullback.condition])
  have ho' : o' ≫ pullback.snd r u = pullback.snd s u := pullback.lift_snd ..
  have sq : IsPullback (pullback.fst s u) o' o (pullback.fst r u) := by
    refine IsPullback.of_bot ?_ (show pullback.fst s u ≫ o = o' ≫ pullback.fst r u
      from (pullback.lift_fst ..).symm) (IsPullback.of_hasPullback r u)
    rw [ho,ho']
    exact C
  haveI : IsOpenImmersion o' := MorphismProperty.of_isPullback sq ‹IsOpenImmersion o›
  exact E'.trivial_ground o' (pullback.snd r u) ho'
    (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom hz

/-- An obstruction at infinitely many places would induce an obstruction
on the simply connected model of the symmetric square. -/
theorem degree_outside_of_first (hp : Variety p) (hz : FirstVanishes (geometricSpace p))
    {n : ℕ} (hn : 0 < n) : DegreeOutside p n := by
  refine outside_of_primes p hp (fun l hl => ?_) hn
  by_contra bad
  obtain ⟨B,hB⟩ := obstruction_sequence p hp hl bad
  cases subsingleton_or_nontrivial X with
  | inl hX =>
    haveI := hp.geometricallyIntegral
    haveI := LocallyQuasiFinite.of_injective (f := p) (Function.injective_of_subsingleton _)
    haveI := IsFinite.of_isProper_of_locallyQuasiFinite p
    haveI := finite_geometricallyIntegral_iso p
    let d := (B 0).d
    let q := structureMap (B 0).L p
    haveI : Mono q := inferInstanceAs (Mono (pullback.snd p (toBase k (B 0).L)))
    have e : d.x = d.y := Subtype.ext ((cancel_mono q).mp (d.x.property.trans d.y.property.symm))
    letI : Fact l.Prime := ⟨hl⟩
    exact one_ne_zero (d.value.symm.trans (by rw [e,sub_self]))
  | inr hX =>
    obtain ⟨d,i,_,_⟩ := hp.projective
    haveI hw := ordered_nonempty (i := i) hp (m := 2) le_rfl
    obtain ⟨M⟩ := resolution_of_positive (i := i) (0 : Fin 2) hp le_rfl
    have sc := square_simply_connected hp hz (Symmetric.Atlas.system p M hp hw)
      M.o M.s M.variety M.ho
    have dist (i : ℕ) : Nonempty (CH0.Distinct (structureMap (B i).L M.s) l) := by
      haveI : CharZero (B i).L := Algebra.charZero_of_charZero k _
      exact M.diagram.carry_distinct (B i).d fun _ he hd =>
        M.realize_cycle hp he (by norm_num; exact hd)
    let D : ℕ → Obstruction M.s l := fun i =>
      { L := (B i).L, data := (B i).data, d := (dist i).some }
    obtain ⟨R,F,_,_,_,_,P,π,hπ,x,y,e,hu⟩ := henselian_of_sequence hl D hB
    haveI := M.variety.smooth
    have A := CurveMap.Plane.etale_agreement M.s l hl.pos
    exact hu (A.henselian π hπ e (simply_connected_residues _ _ M.variety sc l hl) P)

/-- Lemma 2.1(ii) assuming the conclusion of (i). The exceptional set
includes every infinite place and every prime ideal containing n. -/
theorem lemma_2_1_ii_of_picard (hp : Variety p)
    (ht : ∀ n : ℕ, 0 < n → ∀ x : Pic.H (geometricSpace p), n • x = 0 → x = 0)
    (n : ℕ) (hn : 0 < n) :
    ∃ S : Set (Place k), S.Finite ∧
      (∀ w : FinitePlace k, (n : 𝓞 k) ∈ w.maximalIdeal.asIdeal → Place.finite w ∈ S) ∧
      ∀ v ∉ S, ∃ hv : v.isFin, Function.Bijective (reduceMap (dvd_refl n) (deg p v hv)) := by
  obtain ⟨S,hS,H⟩ := degree_comparison p hp
    (degree_outside_of_first hp (first_of_picard hp ht) hn)
  have inj : Function.Injective (fun w : FinitePlace k => w.maximalIdeal.asIdeal) :=
    fun _ _ h => FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext h)
  have hT := (Ring.HasFiniteQuotients.finite_setOf_mem (n : 𝓞 k)
    (Nat.cast_ne_zero.mpr hn.ne')).preimage inj.injOn
  refine ⟨_,hS.union (hT.image Place.finite),fun w hw => Or.inr ⟨w,hw,rfl⟩,?_⟩
  intro v hv
  obtain ⟨hf,_,he⟩ := H v (fun h => hv (Or.inl h))
  exact ⟨hf,he⟩

theorem proposition_4_4_of_picard [Finite (ModuloConstants p)] (hp : Variety p)
    (ht : ∀ n : ℕ, 0 < n → ∀ x : Pic.H (geometricSpace p), n • x = 0 → x = 0)
    (app : CycleApproximation p) : ConjectureEExact p := by
  haveI := hp.nonempty p
  exact completion_of_degree_outside p
    (fun _ hn => degree_outside_of_first hp (first_of_picard hp ht) hn) app

end
end ConjectureE.Transfer
