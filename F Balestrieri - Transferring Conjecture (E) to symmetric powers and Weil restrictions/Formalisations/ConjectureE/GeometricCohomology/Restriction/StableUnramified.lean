import ConjectureE.GeometricCohomology.Restriction.StableProjective
import ConjectureE.GeometricCohomology.Restriction.GenericUnramified

/-! # Differentiating relative differentials using a twisted module -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open scoped KaehlerDifferential
variable {k S A M : Type} [CommRing k] [CommRing S] [Algebra k S] [CommRing A] [Algebra S A]
  [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower S A M]

@[implicit_reducible]
def twistedModule (M : Type) [AddCommGroup M] [Module A M] (E : A →+ A)
    (hE : ∀ a b, E (a*b) = a * E b + b * E a) : Module A (M × M) where
  smul a x := (a • x.1, a • x.2 + E a • x.1)
  mul_smul a b x := by
    change ((a*b) • x.1, (a*b) • x.2 + E (a*b) • x.1) =
      (a • b • x.1, a • (b • x.2 + E b • x.1) + E a • b • x.1)
    rw [hE,add_smul,smul_add,mul_smul,mul_smul,mul_smul,mul_smul,
      smul_comm b (E a),add_assoc]
  one_smul x := by
    have H := hE 1 1
    rw [one_mul,one_mul] at H
    have he : E 1 = 0 := by exact (add_left_cancel (H.symm.trans (add_zero _).symm))
    change ((1 : A) • x.1, (1 : A) • x.2 + E 1 • x.1) = x
    simp [he]
  smul_zero a := by
    change (a • (0 : M), a • (0 : M) + E a • (0 : M)) = (0,0)
    simp
  smul_add a x y := by
    change (a • (x.1+y.1),a • (x.2+y.2) + E a • (x.1+y.1)) =
      (a • x.1,a • x.2 + E a • x.1) + (a • y.1,a • y.2 + E a • y.1)
    ext <;> simp only [Prod.fst_add,Prod.snd_add,smul_add]
    abel
  add_smul a b x := by
    change ((a+b) • x.1,(a+b) • x.2 + E (a+b) • x.1) =
      (a • x.1,a • x.2 + E a • x.1) + (b • x.1,b • x.2 + E b • x.1)
    ext <;> simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add]
    abel
  zero_smul x := by
    change ((0 : A) • x.1,(0 : A) • x.2 + E 0 • x.1) = (0,0)
    simp

def twistedDerivation (d : Derivation S A M) (δ : Derivation k S S) (E : A →+ A)
    (hE : ∀ a b, E (a*b) = a * E b + b * E a)
    (hδ : ∀ s, E (algebraMap S A s) = algebraMap S A (δ s)) :
    letI := twistedModule M E hE
    letI := Module.compHom (M × M) (algebraMap S A)
    Derivation S A (M × M) :=
  letI := twistedModule M E hE
  letI := Module.compHom (M × M) (algebraMap S A)
  { toFun := fun a => (d a, d (E a))
    map_add' := fun a b => by ext <;> simp
    map_smul' := fun s a => by
      change (d (s • a), d (E (s • a))) =
        (algebraMap S A s • d a, algebraMap S A s • d (E a) + E (algebraMap S A s) • d a)
      rw [Algebra.smul_def,hE,hδ,map_add,d.leibniz,d.leibniz,d.leibniz,
        d.map_algebraMap,d.map_algebraMap,smul_zero,smul_zero,add_zero,add_zero,zero_add]
    map_one_eq_zero' := by
      have hg := hE 1 1
      rw [one_mul,one_mul] at hg
      have he : E 1 = 0 := add_left_cancel (hg.symm.trans (add_zero _).symm)
      change (d 1,d (E 1)) = (0,0)
      simp [he]
    leibniz' := fun a b => by
      change (d (a*b),d (E (a*b))) =
        (a • d b,a • d (E b) + E a • d b) + (b • d a,b • d (E a) + E b • d a)
      ext <;> simp only [Prod.fst_add,Prod.snd_add,hE,map_add,d.leibniz]
      abel }

theorem stable_unramified (h : ExtendsDerivations k (algebraMap S A)) :
    Stable k (unramifiedIdeal S A) := by
  intro δ r hr
  obtain ⟨E,hE,hδ⟩ := h δ
  let d := KaehlerDifferential.D S A
  have hr' : ∀ x : Ω[A⁄S], r • x = 0 := Module.mem_annihilator.mp hr
  apply Module.mem_annihilator.mpr
  intro x
  have H : x ∈ Submodule.span A (Set.range d) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction H using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    letI := twistedModule Ω[A⁄S] E hE
    letI := Module.compHom (Ω[A⁄S] × Ω[A⁄S]) (algebraMap S A)
    letI := @IsScalarTower.of_compHom S A (Ω[A⁄S] × Ω[A⁄S]) _ _ _
      (twistedModule Ω[A⁄S] E hE).toMulAction
    let g := twistedDerivation d δ E hE hδ
    have H := congrArg g.liftKaehlerDifferential (hr' (d a))
    rw [← IsScalarTower.algebraMap_smul A,LinearMap.map_smul g.liftKaehlerDifferential,
      Derivation.liftKaehlerDifferential_comp_D,
      map_zero] at H
    have h' := congrArg Prod.snd H
    change algebraMap S A r • d (E a) + E (algebraMap S A r) • d a = 0 at h'
    rwa [hδ,IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,hr',zero_add] at h'
  | zero => rw [smul_zero]
  | add y z _ _ hy hz => rw [smul_add,hy,hz,zero_add]
  | smul a y _ hy => rw [smul_comm,hy,smul_zero]

end
end ConjectureE.GeometricCohomology.Lefschetz
