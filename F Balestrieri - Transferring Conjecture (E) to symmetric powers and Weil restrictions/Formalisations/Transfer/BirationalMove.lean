import Transfer.PrimaryTests
import Transfer.BirationalAction
import ConjectureE.SymmetricModels.MovementOpen

/-! # Move adelic points while retaining primary orthogonality -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Transfer.Birational
open GeometricModels ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y U : Scheme.{0}} {k : Type} [Field k] [NumberField k]
    {p : X ⟶ space k} {q : Y ⟶ space k} [IsProper p] [IsProper q] {P : Finset ℕ}

omit [IsProper p] in
theorem field_pullback_nonempty (j : U ⟶ X) [Nonempty U] (v : Place k) :
    Nonempty ↥(pullback j (projection v.FieldAt p)) := by
  haveI : Surjective (toBase k v.FieldAt) := ⟨Function.surjective_to_subsingleton _⟩
  haveI : Surjective (projection v.FieldAt p) :=
    inferInstanceAs (Surjective (pullback.fst p (toBase k v.FieldAt)))
  obtain ⟨u,_⟩ := (pullback.fst j (projection v.FieldAt p)).surjective (Classical.arbitrary U)
  exact ⟨u⟩

theorem move_open (hp : Variety p) (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U]
    (t : Points p) (n : ℕ+) (v : Place k) :
    ∃ (x : RationalPoint (Adelic.over p v)) (u : space v.FieldAt ⟶ U),
      x.val ≫ projection v.FieldAt p = u ≫ j ∧
        ModN.mkQ n.val (RationalPoint.cls _ x) = ModN.mkQ n.val (RationalPoint.cls _ (t v)) := by
  haveI := field_pullback_nonempty (p := p) j v
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton (Adelic.over p v)
  obtain ⟨x,b,hb,hx⟩ := Movement.move_at v (Adelic.over p v) n.property
    (t v) (pullback.snd j (projection v.FieldAt p))
  exact ⟨x,b ≫ pullback.fst _ _,by rw [← hb,Category.assoc,Category.assoc,pullback.condition],hx⟩

theorem pairing_congr (x y : Points p) (b : Br X) (n : ℕ+) (hb : n.val • b = 0)
    (h : ∀ v, ModN.mkQ n.val (RationalPoint.cls _ (x v)) =
      ModN.mkQ n.val (RationalPoint.cls _ (y v))) :
    completedBrauerManin p (residues (targets p x)) b =
      completedBrauerManin p (residues (targets p y)) b := by
  change (∑ᶠ v, invariant p local_line (canonical k) v (targets p x v) b) =
    ∑ᶠ v, invariant p local_line (canonical k) v (targets p y v) b
  apply finsum_congr
  intro v
  have hm : ModN.mkQ n.val (targets p x v) = ModN.mkQ n.val (targets p y v) :=
    congrArg (reduceMap (dvd_refl n.val) (quotient p v)) (h v)
  exact congrArg (evalMod (invariant p local_line (canonical k) v) hb) hm

/-- Move a primary-orthogonal family into a prescribed nonempty open
without changing any point class modulo the prescribed positive integer. -/
theorem move_primary (hp : Variety p) [Finite (ModuloConstants p)]
    (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U] (t : Points p)
    (ht : PrimaryOrthogonal p P t) (n : ℕ+) :
    ∃ (y : Points p) (u : ∀ v : Place k, space v.FieldAt ⟶ U),
      PrimaryOrthogonal p P y ∧
      (∀ v, (y v).val ≫ projection v.FieldAt p = u v ≫ j) ∧
      ∀ v, ModN.mkQ n.val (RationalPoint.cls _ (y v)) =
        ModN.mkQ n.val (RationalPoint.cls _ (t v)) := by
  obtain ⟨A,hA,hP,ha⟩ := primary_representatives p P
  obtain ⟨N,hn,hN⟩ := common_modulus A hA n
  choose y u hu hy using move_open hp j t N
  refine ⟨y,u,?_,hu,fun v => congrArg (reduceMap (PNat.dvd_iff.mp hn) (AddMonoidHom.id _)) (hy v)⟩
  intro b hb
  obtain ⟨c,hc,he⟩ := ha (modConstants p b) (by
    obtain ⟨r,hr⟩ := hb
    exact ⟨r,by rw [← map_nsmul,hr,map_zero]⟩)
  rw [← point_pairing_modulo p hp y he,pairing_congr y t c N (hN c hc) hy]
  exact ht c (hP c hc)

end
end ConjectureE.Transfer.Birational
