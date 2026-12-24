import ConjectureE.SheafLift.AdicInvariant
import ConjectureE.FinitePlaces.FinitePlaceTransport

/-! # The action on places and the real invariant -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option synthInstance.maxHeartbeats 35000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance high] FinitePlaces.nontriviallyNormed
variable {K E : Type} [Field K] [Field E] [NumberField E]

open NumberField IsDedekindDomain FieldCohomology
open FinitePlaces renaming Completion → CompAt

open Adelic Adelic.Arithmetic
variable [Algebra K E]

/-- The right action on nonzero local Brauer groups. The complex
coordinates are identically zero, so we can fix them. -/
def move (g : Gal(E/K)) : Place E → Place E
  | .finite w => .finite (FinitePlaces.shift g w)
  | .real w h => .real (w.comap g.toAlgHom.toRingHom) (h.comap _)
  | .complex w h => .complex w h

theorem move_one (w : Place E) : move (1 : Gal(E/K)) w = w := by
  cases w with
  | finite v => exact congrArg Place.finite (FinitePlaces.shift_one v)
  | real v h => rfl
  | complex v h => rfl

theorem move_mul (g h : Gal(E/K)) (w : Place E) :
    move (g*h) w = move h (move g w) := by
  cases w with
  | finite v => exact congrArg Place.finite (FinitePlaces.shift_mul g v h)
  | real v h => rfl
  | complex v h => rfl

theorem real_free (g : Gal(E/K)) (w : InfinitePlace E) (hw : w.IsReal)
    (h : move g (.real w hw) = .real w hw) : g = 1 := by
  have he : w.comap g.toAlgHom.toRingHom = w := Place.real.inj h
  have eq := InfinitePlace.comap_embedding_of_isReal g.toAlgHom.toRingHom
    (hw.comap g.toAlgHom.toRingHom)
  rw [he] at eq
  exact AlgEquiv.ext fun x => w.embedding.injective (DFunLike.congr_fun eq.symm x)

theorem unique_two {u v : AddCircle (1 : ℚ)} (hu : (2 : ℕ) • u = 0)
    (hv : (2 : ℕ) • v = 0) (e : u = 0 ↔ v = 0) : u = v := by
  let f := ClassFieldTheory.Brauer.zmodToRationalCircle 2 (by decide)
  obtain ⟨a,rfl⟩ := (ClassFieldTheory.Brauer.mem_range_zmodToRationalCircle_iff 2
    (by decide) u).mpr hu
  obtain ⟨b,rfl⟩ := (ClassFieldTheory.Brauer.mem_range_zmodToRationalCircle_iff 2
    (by decide) v).mpr hv
  have H (i : ZMod 2) : f i = 0 ↔ i = 0 :=
    (map_eq_zero_iff f (ClassFieldTheory.Brauer.zmodToRationalCircle_injective 2 (by decide)))
  have unique : ∀ i j : ZMod 2, (i = 0 ↔ j = 0) → i = j := by decide
  exact congrArg f (unique a b ((H a).symm.trans (e.trans (H b))))

theorem at_real (w v : InfinitePlace E) (hw : w.IsReal) (hv : v.IsReal)
    (b : Brauer.FieldBr ℝ) :
    canonical E (.real w hw) b = canonical E (.real v hv) b := by
  apply unique_two
  · rw [← map_nsmul,Brauer.real_two_smul,map_zero]
  · rw [← map_nsmul,Brauer.real_two_smul,map_zero]
  rw [map_eq_zero_iff _ (canonical_injective _),map_eq_zero_iff _ (canonical_injective _)]

omit [NumberField E] in
theorem real_map (g : Gal(E/K)) (w : InfinitePlace E) (hw : w.IsReal) :
    (InfinitePlace.embedding_of_isReal hw).comp g.toAlgHom.toRingHom =
      InfinitePlace.embedding_of_isReal (hw.comap g.toAlgHom.toRingHom) := by
  ext x
  apply Complex.ofReal_injective
  rw [RingHom.comp_apply,InfinitePlace.embedding_of_isReal_apply,
    InfinitePlace.embedding_of_isReal_apply,
    InfinitePlace.comap_embedding_of_isReal _ (hw.comap _)]
  rfl

end
end ConjectureE.SheafLift.Third
