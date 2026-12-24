import ConjectureE.BrauerGeometry.TensorForms

/-! # Étale charts carrying bases and a generating system of sections -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

open scoped TensorProduct
open Twisted
variable {F H J : Twisted z ⊤ r} {m : ℕ}

open OpenPair
namespace Veronese

variable {E : Twisted z ⊤ 1} {a b : Point z ⊤}

/-- A finite projective module is free on a basic neighbourhood
of any given prime, compatibly with the twisted restriction. -/
theorem free_away (h : F.Bundle m) (t : PrimeSpectrum a.R) :
    ∃ (y : a.R), y ∉ t.asIdeal ∧ Nonempty (Module.Basis (Fin m) (Left y) (F.obj (a.away y))) := by
  haveI := h.finite a
  haveI := h.proj a
  haveI := Module.finitePresentation_of_projective a.R (F.obj a)
  haveI : Module.Free (Localization.AtPrime t.asIdeal)
      (LocalizedModule t.asIdeal.primeCompl (F.obj a)) :=
    Module.mem_freeLocus.mp (by rw [Module.freeLocus_eq_univ]; trivial)
  obtain ⟨y,hy,hfree,_⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    t.asIdeal.primeCompl (LocalizedModule.mkLinearMap t.asIdeal.primeCompl (F.obj a)) (Localization.AtPrime t.asIdeal)
  refine ⟨y,hy,?_⟩
  have hc := Cartesian.of_base (IsLocalizedModule.isBaseChange (Submonoid.powers y) (Left y)
    (LocalizedModule.mkLinearMap (Submonoid.powers y) (F.obj a)))
  have e := hc.transport (F.cart (Arrow.toAway a y)) (.refl a.R _)
  haveI : Module.Free (Left y) (F.obj (a.away y)) := Module.Free.of_equiv e
  haveI : Module.Finite (Left y) (F.obj (a.away y)) := h.finite (a.away y)
  obtain ⟨u,_⟩ : t ∈ Set.range (PrimeSpectrum.comap (algebraMap a.R (Left y))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Left y) y]; exact hy
  haveI := u.nontrivial
  have hm : Module.rankAtStalk (R := Left y) (F.obj (a.away y)) u = m := h.rank (a.away y) u
  rw [Module.rankAtStalk_eq_finrank_of_free] at hm
  exact ⟨Module.finBasisOfFinrankEq (Left y) (F.obj (a.away y)) hm⟩

def alongBasis (f : Arrow a b) (e : Module.Basis (Fin m) a.R (F.obj a)) :
    Module.Basis (Fin m) b.R (F.obj b) :=
  letI := f.hom.toAlgebra
  (e.baseChange b.R).map (F.cart f).equiv

theorem alongBasis_apply (f : Arrow a b) (e : Module.Basis (Fin m) a.R (F.obj a))
    (i : Fin m) : alongBasis f e i = F.map f (e i) := by
  letI := f.hom.toAlgebra
  rw [alongBasis,Module.Basis.map_apply,Module.Basis.baseChange_apply,
    Cartesian.equiv_tmul,one_smul]

def lineEquiv (e : Module.Basis (Fin 1) a.R (F.obj a)) : a.R ≃ₗ[a.R] F.obj a :=
  ((LinearEquiv.funUnique (Fin 1) a.R a.R).symm.trans e.equivFun.symm)

theorem lineEquiv_one (e : Module.Basis (Fin 1) a.R (F.obj a)) :
    lineEquiv e 1 = e 0 := by
  apply e.equivFun.injective
  simp only [lineEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  funext i
  fin_cases i
  simp

/-- Local coordinates on the underlying module and the common line.
Every basis of the line gives a full set of generators here. -/
structure Frame (D : Coordinates E) (m : ℕ) where
  pt : Point z ⊤
  e : Module.Basis (Fin (m+1)) pt.R (E.obj pt)
  l : Module.Basis (Fin 1) pt.R (D.L.obj pt)
  full : Full D (l 0)

variable (D : Coordinates E)

/-- Refine an arbitrary twisted probe at the specified prime. -/
theorem frame_near (h : E.Bundle (m+1)) (a : Point z ⊤) (t : PrimeSpectrum a.R) :
    ∃ (C : Frame D m) (f : Arrow a C.pt) (y : PrimeSpectrum C.pt.R),
      PrimeSpectrum.comap f.hom y = t := by
  obtain ⟨U,ht,hF⟩ := D.spans (a.P.map t)
  obtain ⟨_,⟨r,rfl⟩,hr,hu⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show t ∈ ((a.P.map ⁻¹ᵁ U).1 : Set (PrimeSpectrum a.R)) from ht) (a.P.map ⁻¹ᵁ U).isOpen
  have inside : (a.away r).P.Inside U := by
    intro s
    apply hu
    change PrimeSpectrum.comap (algebraMap a.R (Left r)) s ∈ (PrimeSpectrum.basicOpen r : Set _)
    rw [← PrimeSpectrum.localization_away_comap_range (Left r)]
    exact ⟨s,rfl⟩
  obtain ⟨u,eu⟩ : t ∈ Set.range (PrimeSpectrum.comap (algebraMap a.R (Left r))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Left r) r]; exact hr
  obtain ⟨s,hs,⟨e⟩⟩ := free_away (a := a.away r) h u
  obtain ⟨v,ev⟩ : u ∈ Set.range (PrimeSpectrum.comap (algebraMap (a.away r).R (Left s))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Left s) s]; exact hs
  let b := (a.away r).away s
  obtain ⟨g,hg,⟨l⟩⟩ := free_away (a := b) D.bundle v
  obtain ⟨w,ew⟩ : v ∈ Set.range (PrimeSpectrum.comap (algebraMap b.R (Left g))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Left g) g]; exact hg
  let d := Arrow.toAway b g
  let j := (Arrow.toAway (a.away r) s).trans d
  have hi := hF (b.away g) (inside.restrict j.base) (lineEquiv l)
  rw [lineEquiv_one] at hi
  refine ⟨⟨b.away g, alongBasis d e, l, hi⟩,(Arrow.toAway a r).trans j,w,?_⟩
  change PrimeSpectrum.comap (algebraMap a.R (Left r))
    (PrimeSpectrum.comap (algebraMap (a.away r).R (Left s))
      (PrimeSpectrum.comap (algebraMap b.R (Left g)) w)) = t
  rw [ew,ev,eu]

/-- The projective presentations on frames cover the entire variety. -/
theorem frame_cover (h : E.Bundle (m+1)) (t : X) :
    ∃ C : Frame D m, t ∈ Set.range C.pt.P.map := by
  obtain ⟨i,u,rfl⟩ := X.affineCover.exists_eq t
  let U : Probe X := ⟨_,X.affineCover.f i⟩
  obtain ⟨S,_,_,_,_,y,e⟩ := U.point z
  let a : Point z ⊤ := ⟨U.refine S,fun _ => trivial,y,e⟩
  obtain ⟨s,hs⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := U.R) (B := S) u
  obtain ⟨C,f,w,hw⟩ := frame_near D h a s
  refine ⟨C,w,?_⟩
  rw [← f.base.comm]
  exact (congrArg a.P.map hw).trans (congrArg U.map hs)

end Veronese
end Twist
end
end ConjectureE.Gabber
