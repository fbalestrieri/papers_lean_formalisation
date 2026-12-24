import ConjectureE.Hypersurface.EquationTests

/-! # Gluing affine equations which agree up to a unit -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hypersurface
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open ProjectiveSpace ProjectiveSpace.Equations

variable {X : Scheme.{0}} {k I S : Type} [Field k] [SemilatticeInf S]
    {p : X ⟶ Spec (.of k)} {D : ChartRings S} {L : Equations D I}

structure ChartEquations (L : Equations D I) where
  r : ∀ V : L.Triv, V.R
  compat : ∀ {V W : L.Triv} (e : V ≤ W), ∃ c : V.R,
    IsUnit c ∧ Triv.restrict e (r W) = c * r V

namespace ChartEquations

variable (E : ChartEquations L) {U V W : L.Triv}

theorem square (e : V ≤ W) :
    ∃ q, IsPullback q (zeroι (E.r V)) (zeroι (E.r W)) (sp (Triv.restrict e)) := by
  apply square_of_factors
  intro B b
  obtain ⟨f,rfl⟩ := sp_surjective b
  obtain ⟨c,hc,he⟩ := E.compat e
  rw [sp_comp,factors_zero,factors_zero,RingHom.comp_apply,he,map_mul]
  exact ((hc.map f).mul_right_eq_zero).symm

def diagram : L.Triv ⥤ Scheme.{0} where
  obj V := Spec (.of (eqRing (E.r V)))
  map e := (E.square (leOfHom e)).choose
  map_id V := by
    rw [← cancel_mono (zeroι (E.r V)),(E.square (leOfHom (𝟙 V))).choose_spec.w,
      show leOfHom (𝟙 V) = le_refl V from rfl,Triv.restrict_id]
    change _ ≫ Spec.map (𝟙 _) = _
    rw [Spec.map_id,Category.id_comp,Category.comp_id]
  map_comp {U V W} e f := by
    rw [← cancel_mono (zeroι (E.r W)),(E.square _).choose_spec.w,Category.assoc,
      (E.square _).choose_spec.w,← Category.assoc,(E.square _).choose_spec.w,
      Category.assoc,sp_comp (Triv.restrict (leOfHom f)) (Triv.restrict (leOfHom e)),
      Triv.restrict_comp]

variable (A : Atlas p D) (h : A.Covers L)

def gluing : Scheme.Cover.RelativeGluingData (A.refined L h) where
  functor := E.diagram
  natTrans :=
    { app := fun V => zeroι (E.r V)
      naturality := fun _ _ e => (E.square (leOfHom e)).choose_spec.w }
  equifibered := fun _ _ e => (E.square (leOfHom e)).choose_spec

abbrev inclusion := (E.gluing A h).toBase

theorem chart_square (V : L.Triv) :
    IsPullback (colimit.ι (E.gluing A h).functor V) (zeroι (E.r V))
      (E.inclusion A h) (A.inc V.U) :=
  ((E.gluing A h).isPullback_natTrans_ι_toBase V).flip

theorem equation (V : L.Triv) : Equation (E.inclusion A h) (A.inc V.U) (E.r V) :=
  Equation.of_square (E.chart_square A h V)

instance inclusion_closed : IsClosedImmersion (E.inclusion A h) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion)
    (A.refined L h)).mpr
  intro V
  change IsClosedImmersion (pullback.snd (E.inclusion A h) (A.inc (V : L.Triv).U))
  rw [← (E.chart_square A h V).isoPullback_inv_snd]
  infer_instance

end ChartEquations

end
end ConjectureE.Hypersurface
