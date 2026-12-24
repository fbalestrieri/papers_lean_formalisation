import ConjectureE.GeometricCohomology.CochainMap

/-! # Evaluation of cohomology on cycles, naturally in both variables -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Cohomology

open CategoryTheory AlgebraicTopology

variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}

abbrev cycles (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :=
  LinearMap.ker (C.d n (n-1)).hom

def cyclePush (f : C ⟶ D) (n : ℕ) : cycles C n →+ cycles D n where
  toFun x := ⟨(f.f n).hom x.val,by
    change (D.d n (n-1)).hom ((f.f n).hom x.val) = 0
    rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,f.comm,ModuleCat.hom_comp,
      LinearMap.comp_apply,show (C.d n (n-1)).hom x.val = 0 from x.property,map_zero]⟩
  map_zero' := Subtype.ext (map_zero (f.f n).hom)
  map_add' x y := Subtype.ext (map_add (f.f n).hom x.val y.val)

def onCycles (K : Type) [CommRing K] (z : cycles C n) : cocycles C K n →ₗ[K] K where
  toFun x := x.val z.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation on the given integral cycle. -/
def evaluate (K : Type) [CommRing K] (z : cycles C n) : H C K n →ₗ[K] K :=
  (boundaries C K n).liftQ (onCycles K z) (by
    rintro _ ⟨x,rfl⟩
    change x ((C.d n (n-1)).hom z.val) = 0
    rw [show (C.d n (n-1)).hom z.val = 0 from z.property,map_zero])

theorem evaluate_map (f : C ⟶ D) (φ : K →+* L) (z : cycles C n) (x : H D K n) :
    evaluate L z (induced f φ n x) = φ (evaluate K (cyclePush f n z) x) := by
  obtain ⟨a,rfl⟩ := (boundaries D K n).mkQ_surjective x
  rfl

theorem evaluate_pull (f : C ⟶ D) (z : cycles C n) (x : H D K n) :
    evaluate K z (pull f K n x) = evaluate K (cyclePush f n z) x :=
  evaluate_map f (RingHom.id _) z x

end Node.Cohomology

end
end ConjectureE.GeometricCohomology
