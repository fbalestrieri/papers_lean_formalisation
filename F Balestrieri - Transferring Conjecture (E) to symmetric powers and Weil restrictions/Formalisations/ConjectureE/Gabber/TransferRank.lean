import ConjectureE.Gabber.PositiveRanks

/-! # Transfer of a constant rank through a finite free algebra -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι J : Type}

open scoped TensorProduct

variable [Algebra R S] [Module.Finite R S] [Free R S]
    {M : Type} [AddCommGroup M] [Module S M] {d r : ℕ}

theorem projective_restrict [Module R M] [IsScalarTower R S M]
    [Module.Finite S M] [Projective S M] :
    Module.Finite R M ∧ Projective R M := by
  obtain ⟨N,_,_,_,_,h⟩ := finite_complement S M
  letI := Module.compHom N (algebraMap R S)
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI := Module.Finite.trans (R := R) S (M × N)
  haveI := Module.Free.trans (R := R) (S := S) (M := M × N)
  exact finite_projective_left (LinearEquiv.refl R (M × N))

def FinProj.forget (R : Type) [CommRing R] [Algebra R S] [Module.Finite R S] [Free R S]
    (A : FinProj S) : FinProj R := by
  letI := Module.compHom A.obj (algebraMap R S)
  haveI : IsScalarTower R S A.obj := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI := (projective_restrict (R := R) (S := S) (M := A.obj)).1
  haveI := (projective_restrict (R := R) (S := S) (M := A.obj)).2
  exact pack R A.obj

theorem FinProj.forget_rank [m : Module R M] [IsScalarTower R S M]
    [Module.Finite S M] [Projective S M] (p : PrimeSpectrum R) :
    rankAtStalk ((pack S M).forget R) p = rankAtStalk M p := by
  have e : m = Module.compHom M (algebraMap R S) :=
    Module.ext' _ _ (fun r x => (IsScalarTower.algebraMap_smul S r x).symm)
  subst m
  rfl

namespace KZero

def transfer (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    [Free R S] : KZero S →+ KZero R :=
  extend (fun A => cl (A.forget R))
    (fun A B e => by
      exact congr { e with map_smul' := fun r x => e.map_smul (algebraMap R S r) x })
    (fun A B => by
      rw [← cl_sum]
      exact congr (LinearEquiv.refl R ((A.forget R) × (B.forget R))))

theorem transfer_cl (A : FinProj S) :
    transfer R S (cl A) = cl (A.forget R) := extend_cl _ _ _ _

theorem transfer_rank [Nontrivial S] [Algebra k S] [Infinite k] (h : Generated k S d)
    [Module R M] [IsScalarTower R S M] [Module.Finite S M] [Projective S M]
    (hr : ∀ q : PrimeSpectrum S, rankAtStalk M q = r) (p : PrimeSpectrum R) :
    rankAtStalk M p = r * rankAtStalk S p := by
  let v := (rank p).toAddMonoidHom.comp (transfer R S)
  have he (A : FinProj S) : v (cl A) = rankAtStalk (A.forget R) p := by
    change rank p (transfer R S (cl A)) = _
    rw [transfer_cl,rank_cl]
  have hv := positive_rank h v (fun A => by rw [he]; omega) (pack S M) hr
  rw [he,he,FinProj.forget_rank,FinProj.forget_rank] at hv
  exact_mod_cast hv

end KZero

end
end ConjectureE.Gabber
