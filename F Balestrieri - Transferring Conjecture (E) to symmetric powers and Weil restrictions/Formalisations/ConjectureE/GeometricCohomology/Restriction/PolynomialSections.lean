import ConjectureE.GeometricCohomology.Restriction.AnalyticFrames

/-! # Polynomial sections inside the analytic sections of projective twists -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

open Cartan CategoryTheory.Limits ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
  {i : Y ⟶ X} {F : MvPolynomial (Fin (n+1)) ℂ} {ι : Type}

local notation "Idx" => Fin (n+1)
local notation "Poly" => MvPolynomial Idx ℂ
variable (hj : j ≫ projectiveStructure ℂ n = p) {l t : Fin (n+1)} {k : ℕ}

def twisting (d : ℕ) : Line (arcs p) Idx where
  U := patch hj
  opened := patch_open hj
  covered := patch_cover hj
  g a b x := ratio hj a b x ^ d
  hol a b x h := (ratio_hol hj a b x h.1).pow d
  self a x _ := by rw [ratio_self,one_pow]
  cocycle a b c x ha hb _ := by rw [← mul_pow,← ratio_scale ha hb c]

abbrev LocalSections (d : ℕ) := (twisting hj d).sections

def polySection (hF : F.IsHomogeneous d) : LocalSections hj d :=
  (twisting hj d).makeSection (fun a => value hj a F) (fun a => value_hol _ a _)
    (fun _ _ _ ha hb => value_scale ha hb hF)

def polynomial (d : ℕ) : Submodule ℂ (LocalSections hj d) where
  carrier := {s | ∃ F : Poly, F.IsHomogeneous d ∧
    ∀ a x, x ∈ patch hj a → s.val a x = value hj a F x}
  add_mem' := by
    rintro s t ⟨P,hP,h⟩ ⟨Q,hQ,l⟩
    refine ⟨P+Q,hP.add hQ,fun a x hx => ?_⟩
    simp only [Submodule.coe_add,Pi.add_apply,h _ _ hx,l _ _ hx,value,map_add]
  smul_mem' := by
    rintro c s ⟨P,hP,h⟩
    refine ⟨MvPolynomial.C c * P,by simpa using (MvPolynomial.isHomogeneous_C _ c).mul hP,
      fun a x hx => ?_⟩
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,h _ _ hx,value,
      map_mul,MvPolynomial.eval_C,smul_eq_mul]
  zero_mem' := ⟨0,MvPolynomial.isHomogeneous_zero _ _ _,fun _ _ _ => by simp [value]⟩

variable {hj}

theorem polySection_apply (hF : F.IsHomogeneous d) {x : Pt p} (hx : x ∈ patch hj l) :
    (polySection hj hF).val l x = value hj l F x :=
  Set.indicator_of_mem hx _

theorem polySection_mem (hj : j ≫ projectiveStructure ℂ n = p) (hF : F.IsHomogeneous d) :
    polySection hj hF ∈ polynomial hj d :=
  ⟨F,hF,fun _ _ hx => polySection_apply hF hx⟩

def multiply (s : LocalSections hj k) (d : ℕ) :
    LocalSections hj d →ₗ[ℂ] LocalSections hj (d+k) where
  toFun t := by
    refine ⟨fun a x => t.val a x * s.val a x,fun a => (t.2.1 a).mul (s.2.1 a),?_,?_⟩
    · intro a x hx
      simp only [t.2.2.1 a x hx,zero_mul]
    intro a b x ha hb
    dsimp only
    rw [t.2.2.2 a b x ha hb,s.2.2.2 a b x ha hb,mul_mul_mul_comm]
    exact congrArg (fun w => w * _) (pow_add (ratio hj a b x) d k).symm
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => funext fun _ => mul_assoc _ _ _)

theorem multiply_apply (s : LocalSections hj k) (t : LocalSections hj d) (a : Idx) (x : Pt p) :
    (multiply s d t).val a x = t.val a x * s.val a x := rfl

theorem multiply_polynomial {s : LocalSections hj k} {t : LocalSections hj d}
    (hs : s ∈ polynomial hj k) (ht : t ∈ polynomial hj d) :
    multiply s d t ∈ polynomial hj (d+k) := by
  obtain ⟨P,hP,h⟩ := ht
  obtain ⟨Q,hQ,l⟩ := hs
  refine ⟨P*Q,hP.mul hQ,fun a x hx => ?_⟩
  rw [multiply_apply,h _ _ hx,l _ _ hx]
  exact (map_mul _ _ _).symm

def multiplyPoly {s : LocalSections hj k} (hs : s ∈ polynomial hj k) (d : ℕ) :
    polynomial hj d →ₗ[ℂ] polynomial hj (d+k) :=
  ((multiply s d).comp (polynomial hj d).subtype).codRestrict _
    (fun t => multiply_polynomial hs t.2)
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
