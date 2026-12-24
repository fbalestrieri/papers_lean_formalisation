import ConjectureE.BrauerGeometry.TraceField
import ConjectureE.SheafLift.RootSections

/-! # Evaluating a two-cocycle on a split arc -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left
variable {U : X.Etale} {δ γ : U ⟶ U} {p : U.left ⟶ space k}

def constantUnit (U : X.Etale) (p : U.left ⟶ space k) : Additive kˣ →+ Sec (G X) U :=
  (sectionsUnits U).toAddMonoidHom.comp
    (Units.map (scalar p).toMonoidHom).toAdditive

theorem constantUnit_apply (a : Additive kˣ) :
    constantUnit U p a = unitSection X U
      (Units.map (scalar p).toMonoidHom a.toMul) := rfl

theorem constantUnit_fixed (hd : δ.left ≫ p = p) (a : Additive kˣ) :
    res (G X) δ (constantUnit U p a) = constantUnit U p a := by
  rw [constantUnit_apply]
  refine (map_unitSection δ _).trans ?_
  apply congrArg (unitSection X U)
  apply Units.ext
  exact scalar_natural p p δ.left (RingHom.id k)
    (by rw [hd,show spec (RingHom.id k) = 𝟙 _ from Spec.map_id _,Category.comp_id]) _

variable [Algebra F E] [Algebra.Etale F E] [Algebra k E]

theorem constantUnit_pull (x : space F ⟶ X) (i : space E ⟶ U.left)
    (hi : i ≫ U.hom = (test F E).hom ≫ x) (hp : i ≫ p = spec (algebraMap k E))
    (a : Additive kˣ) :
    pull x (inverseImageUnits x) i hi (constantUnit U p a) =
      unit F E (Units.map (algebraMap k E).toMonoidHom a.toMul) := by
  rw [constantUnit_apply,pull_units,unit_def]
  apply congrArg (unitSection (space F) (test F E))
  apply Units.ext
  have he := scalar_natural p (𝟙 (space E)) i (algebraMap k E)
    (hp.trans (Category.id_comp _).symm) a.toMul.val
  simp only [scalar,Scheme.Hom.id_appTop,Category.comp_id] at he
  exact he

theorem pair_specialization (x : space F ⟶ X) (i : space E ⟶ U.left)
    (hi : i ≫ U.hom = (test F E).hom ≫ x) (hp : i ≫ p = spec (algebraMap k E))
    (σ ρ : E →ₐ[F] E)
    (hδ : i ≫ δ.left = spec σ.toRingHom ≫ i)
    (hγ : i ≫ γ.left = spec ρ.toRingHom ≫ i)
    {z : integers X ⟶ two (G X)} {a b d : Additive kˣ}
    (h : PairDefect (G X) δ γ (value z U) (constantUnit U p a) (constantUnit U p b) (constantUnit U p d)) :
    PairDefect (gm F) (arrow σ) (arrow ρ) (value (representative x z) (test F E))
      (unit F E (Units.map (algebraMap k E).toMonoidHom a.toMul))
      (unit F E (Units.map (algebraMap k E).toMonoidHom b.toMul))
      (unit F E (Units.map (algebraMap k E).toMonoidHom d.toMul)) := by
  let m := ChainMap.fromPull (T := U) (V := test F E) x (inverseImageUnits x) i hi
  have h₀ : m.second (value z U) = value (representative x z) (test F E) :=
    pull_value (U := U) (V := test F E) x _ z i hi
  have he (j : U ⟶ U) (l : test F E ⟶ test F E) (hj : i ≫ j.left = l.left ≫ i) :
      m.Square m j l := ChainMap.square (T := U) (U := U) (V := test F E) (W := test F E)
        x (inverseImageUnits x) i hi i hi j l hj
  have H := h.push m (he δ (arrow σ) hδ) (he γ (arrow ρ) hγ)
  have hc (d : Additive kˣ) : m.coeff (constantUnit U p d) =
      unit F E (Units.map (algebraMap k E).toMonoidHom d.toMul) :=
    constantUnit_pull x i hi hp d
  rwa [h₀,hc,hc,hc] at H

end
end ConjectureE.BrauerGeometry.Trace
