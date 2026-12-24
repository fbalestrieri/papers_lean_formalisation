import ConjectureE.SheafLift.AffineTorsors

/-! # Evaluation over extensions of the constants -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal Polynomial
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

attribute [local instance] Polynomial.algebra inverse_left inverse_additive

variable (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]

theorem field_etale : Algebra.Etale k K :=
  { formallyEtale := Algebra.FormallyEtale.of_isSeparable k K
    finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }

theorem constants_etale : Algebra.Etale k[X] K[X] := by
  letI := field_etale k K
  exact Algebra.Etale.of_equiv (Algebra.IsPushout.equiv k k[X] K K[X])

attribute [local instance] field_etale constants_etale

abbrev onField (g : K ≃ₐ[k] K) : test k K ⟶ test k K := arrow g.toAlgHom

theorem field_torsor : Torsor (overTop k K) (onField k K) := by
  haveI : Subsingleton (Brauer.topTest (space k)).left := inferInstanceAs (Subsingleton (Spec (.of k)))
  haveI : Surjective (overTop k K).left := ⟨fun _ =>
    ⟨IsLocalRing.closedPoint K,Subsingleton.elim _ _⟩⟩
  apply torsor_of_action (𝟙 (space k)) _ (fun g : K ≃ₐ[k] K => g.toAlgHom)
    rfl (fun _ _ => rfl) (fun _ => (Brauer.terminalTest _).hom_ext _ _)
  · intro g h e
    exact AlgEquiv.ext fun a => DFunLike.congr_fun e a
  intro D _ _ _ _ a b _
  let f := IsScalarTower.toAlgHom k D (FractionRing D)
  obtain ⟨g,hg⟩ := normal_embeddings (f.comp a) (f.comp b)
  exact ⟨g,AlgHom.ext fun x => IsFractionRing.injective D (FractionRing D) (hg x)⟩

variable {k K}

def polyAction (g : K ≃ₐ[k] K) : K[X] →ₐ[k[X]] K[X] where
  __ := mapRingHom g.toRingEquiv.toRingHom
  commutes' p := by
    change (p.map (algebraMap k K)).map g.toRingEquiv.toRingHom = p.map (algebraMap k K)
    rw [map_map,show g.toRingEquiv.toRingHom.comp (algebraMap k K) = algebraMap k K from
      g.toAlgHom.comp_algebraMap]

abbrev onLine (g : K ≃ₐ[k] K) : test k[X] K[X] ⟶ test k[X] K[X] :=
  arrow (polyAction g)

theorem action_mul (g h : K ≃ₐ[k] K) : onLine (g*h) = onLine g ≫ onLine h := by
  rw [onLine,onLine,onLine,arrow_comp]
  apply congrArg arrow
  apply AlgHom.ext
  intro p
  exact (map_map h.toRingEquiv.toRingHom g.toRingEquiv.toRingHom p).symm

theorem eval_over (t : k) :
    spec (evalRingHom (algebraMap k K t)) ≫ (test k[X] K[X]).hom =
      (test k K).hom ≫ spec (evalRingHom t) := by
  change _ ≫ spec (algebraMap k[X] K[X]) = spec (algebraMap k K) ≫ _
  rw [spec_comp,spec_comp]
  apply congrArg spec
  exact RingHom.ext fun p => eval_map_apply (algebraMap k K) t

theorem eval_commutes (t : k) (g : K ≃ₐ[k] K) :
    spec (evalRingHom (algebraMap k K t)) ≫ (onLine g).left =
      (onField k K g).left ≫ spec (evalRingHom (algebraMap k K t)) := by
  change _ ≫ spec (polyAction g).toRingHom = spec g.toAlgHom.toRingHom ≫ _
  rw [spec_comp,spec_comp]
  apply congrArg spec
  apply RingHom.ext
  intro p
  have he := eval_map_apply (p := p) g.toAlgHom.toRingHom (algebraMap k K t)
  rw [show g.toAlgHom.toRingHom (algebraMap k K t) = _ from g.commutes t] at he
  exact he

theorem eval_same (x : K[X]ˣ) (s t : K) :
    Units.map (evalRingHom s).toMonoidHom x = Units.map (evalRingHom t).toMonoidHom x := by
  apply Units.ext
  change eval s x.val = eval t x.val
  obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp x.isUnit
  rw [← hc,eval_C,eval_C]

abbrev lineClass (k : Type) [Field k] := integers (space k[X]) ⟶ two (gm k[X])

theorem equal_at_points (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (a : lineClass k) (h : Lifts (gm k[X]) (value a (test k[X] K[X]))) (s t : k) :
    cohomologicalPullback (Family.atMap s) 2 (classOf.{0} a) =
      cohomologicalPullback (Family.atMap t) 2 (classOf.{0} a) := by
  obtain ⟨c,hc⟩ := has_defect_of_lift (r := onLine (k := k) (K := K)) action_mul
    (fun g => res_value a (onLine g)) h (pid_lift k[X] K[X])
  let m := fun (t : k) => pull (U := test k[X] K[X]) (V := test k K) (spec (evalRingHom t)) (inverseImageUnits _)
    (spec (evalRingHom (algebraMap k K t))) (eval_over (K := K) t)
  have he (z : Sec (gm k[X]) (test k[X] K[X])) : m s z = m t z := by
    obtain ⟨x,rfl⟩ := (unit_bijective k[X] K[X]).surjective z
    dsimp only [m]
    rw [pull_unit,pull_unit,eval_same x (algebraMap k K s) (algebraMap k K t)]
  rw [pull_class,pull_class]
  have atPt (r : k) : HasDefect (gm k) (onField k K)
      (value (representative (Family.atMap r) a) _) (fun g g' => m r (c g g')) :=
    hc.atPoint (Family.atMap r) (inverseImageUnits _) _ (eval_over (K := K) r) _ (eval_commutes r)
  apply (field_torsor k K).compare (atPt s)
  simp_rw [he]
  exact atPt t

def SplitsLine (k : Type) [Field k] : Prop :=
  ∀ a : lineClass k, ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (_ : FiniteDimensional k K) (_ : IsGalois k K), Lifts (gm k[X]) (value a (test k[X] K[X]))

theorem line_agreement (h : SplitsLine k) : Brauer.LineAgreement k := by
  apply AddMonoidHom.ext
  intro b
  apply Subtype.ext
  change cohomologicalPullback (Family.atMap (0 : k)) 2 b.val =
    cohomologicalPullback (Family.atMap (1 : k)) 2 b.val
  obtain ⟨a,ha⟩ := represented b.val
  obtain ⟨K,_,_,_,_,hl⟩ := h a
  rw [← ha]
  exact equal_at_points K a hl 0 1

end
end ConjectureE.SheafLift
