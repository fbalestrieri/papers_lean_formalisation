import ConjectureE.Weil.SplitCounit
import ConjectureE.Adic.AdicClosure
import ConjectureE.SheafLift.InvariantLift
import ConjectureE.Weil.OrbitTransfer

/-! # Descent of Kummer classes on a Weil restriction

When the first geometric Kummer groups vanish, a compatible tuple of
conjugate classes lifts to one arithmetic class at a higher level. The
geometric decomposition then gives surjectivity of the trace in (6.1).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Weil.Kummer
open SheafLift SheafLift.Third SheafLift.RootTrace Infinitesimal Brauer
open ConjectureE.Weil
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000
set_option maxRecDepth 3500

theorem pull_comp {T U V : Scheme.{0}} {n : ℕ} (a : T ⟶ U) (b : U ⟶ V) (x : H V n 2) :
    rootsPullback a n 2 (rootsPullback b n 2 x) = rootsPullback (a ≫ b) n 2 x :=
  DFunLike.congr_fun (rootsPullback_comp a b n 2).symm x

variable {k K Ω : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Field Ω] {X R : Scheme.{0}} (s : R ⟶ space k) (p : X ⟶ space K) {n : ℕ}

theorem modulo_eq (hs : Variety s) (hn : 0 < n) (hz : FirstZero s n)
    (x y : H R n 2) (he : geomRestriction s n x = geomRestriction s n y) :
    modConstants s (kummerBrauer R n hn x) = modConstants s (kummerBrauer R n hn y) := by
  haveI := hs.smooth
  haveI := hs.proper s
  haveI := hs.geometricallyIntegral
  have h : x - y ∈ (geomRestriction s n).ker := by
    rw [AddMonoidHom.mem_ker,map_sub,he,sub_self]
  obtain ⟨z,hz'⟩ := geometric_kernel hn hz h
  rw [← sub_eq_zero,← map_sub,← map_sub,← hz',← kummerBrauer_natural]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩

/-- Arithmetic lifting over a specified algebraic closure. -/
theorem lift_over [Algebra K Ω] [IsAlgClosure K Ω] (hp : Variety p)
    (hn : 0 < n) (hz : FirstZero p n) (u : H (scalarExtension Ω p) n 2)
    (hu : ∀ g : Gal(Ω/K), rootsPullback (scalarAutomorphism p g) n 2 u = u) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (h : n ∣ m) (x : H X m 2),
      rootsPullback (extensionProjection Ω p) m 2 x = increase h u := by
  haveI := hp.smooth
  haveI := hp.proper p
  haveI := hp.geometricallyIntegral
  let e := IsAlgClosure.equiv K Ω (AlgebraicClosure K)
  let f := (Adic.closureIso e p).hom
  let v := rootsPullback f n 2 u
  have hv : v ∈ invariantH2 p n := by
    intro g
    change rootsPullback (scalarAutomorphism p g) n 2 (rootsPullback f n 2 u) = _
    rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,Adic.closure_action,
        rootsPullback_comp,AddMonoidHom.comp_apply,hu]
  obtain ⟨m,hm,h,x,hx⟩ := invariant_lift p hn hz ⟨v,hv⟩
  refine ⟨m,hm,h,x,(roots_bijective f m 2).1 ?_⟩
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,Adic.closureIso_fst,increase_pull]
  exact hx

variable [Algebra k K] [Module.Finite k K] [Algebra k Ω]
  (f : scalarExtension K s ⟶ X) (hf : f ≫ p = extensionStructure K s)

omit [NumberField k] [NumberField K] in
/-- Once the sum of geometric pullbacks is injective, the components of
the restriction of a global class are Galois compatible. -/
theorem compatible (hinj : Function.Injective (orbitSum s p f hf (Ω := Ω) (n := n)))
    (y : H R n 2) (u : OrbitClasses (k := k) p Ω n)
    (hu : orbitSum s p f hf u = rootsPullback (extensionProjection Ω s) n 2 y) :
    Compatible p u := by
  intro a b g h
  have he : translateOrbit p u g = u := by
    apply hinj
    rw [translateOrbit_sum,hu,← AddMonoidHom.comp_apply,← rootsPullback_comp,
      scalarAutomorphism_projection]
  exact (translateOrbit_apply p a u g b h).symm.trans (congrFun he b)

/-- A single arithmetic class lifts the entire orbit at a higher level. -/
theorem lift_orbit [IsAlgClosure k Ω] (hp : Variety p)
    (hn : 0 < n) (hz : FirstZero p n)
    (u : OrbitClasses (k := k) p Ω n) (hu : Compatible p u) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (e : n ∣ m) (x : H X m 2), ∀ b : K →ₐ[k] Ω,
      rootsPullback (forgetFactor p b) m 2 x = increase e (u b) := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  let a : K →ₐ[k] Ω := IsAlgClosed.lift
  letI : Algebra K Ω := a.toRingHom.toAlgebra
  haveI : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm
  haveI : IsAlgClosure K Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) K⟩
  have hfix (g : Gal(Ω/K)) : rootsPullback (scalarAutomorphism p g) n 2 (u a) = u a := by
    have h : (g.restrictScalars k).toAlgHom.comp a = a := AlgHom.ext (fun x => g.commutes x)
    exact hu a a _ h
  obtain ⟨m,hm,e,x,hx⟩ := lift_over p hp hn hz _ hfix
  refine ⟨m,hm,e,x,?_⟩
  change rootsPullback (forgetFactor p a) m 2 x = increase e (u a) at hx
  intro b
  obtain ⟨g,hg⟩ := transitive_embeddings a b
  rw [← conjugateArrow_fst p a b g hg,rootsPullback_comp,
    AddMonoidHom.comp_apply,hx,increase_pull,hu a b g hg]

local notation "F" => AlgebraicClosure k

/-- Surjectivity of the single Weil map in (6.1), assuming its geometric
Kummer decomposition and vanishing of the first Kummer groups. -/
theorem trace_surjective (hs : Variety s) (hp : Variety p)
    (hs' : ∀ n : ℕ, 0 < n → FirstZero s n) (hp' : ∀ n : ℕ, 0 < n → FirstZero p n)
    (bij : ∀ n : ℕ, 0 < n → Function.Bijective
      (pullSum (ConjectureE.Weil.geometricProjection s p f hf (Ω := F)) n)) :
    Function.Surjective (traceModulo s p f hf) := by
  intro b
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (Br₀ s) b
  obtain ⟨n,hn,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (Brauer.torsion z)
  obtain ⟨y,hy⟩ := kummer_lift_of_charZero R n s hn z hz
  have he : kummerBrauer R n hn y = z := Subtype.ext hy
  have H : Function.Bijective (orbitSum s p f hf (Ω := F) (n := n)) := bij n hn
  obtain ⟨u,hu⟩ := H.2 (rootsPullback (extensionProjection F s) n 2 y)
  obtain ⟨m,hm,e,x,hx⟩ := lift_orbit p hp hn (hp' n hn) u (compatible s p f hf H.1 y u hu)
  have he' : geomRestriction s m (transferRoots s f m x) =
      geomRestriction s m (increase e y) := by
    change rootsPullback (extensionProjection F s) m 2 _ =
      rootsPullback (extensionProjection F s) m 2 _
    rw [split_transferRoots s p f hf,increase_pull,← hu,ConjectureE.Weil.orbitSum,increase_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hx,increase_pull]
  have h := modulo_eq s hs hm (hs' m hm) _ _ he'
  rw [increase_brauer e hn hm,he,transferRoots_brauer] at h
  exact ⟨modConstants p (kummerBrauer X m hm x),h⟩

end
end ConjectureE.Transfer.Weil.Kummer
