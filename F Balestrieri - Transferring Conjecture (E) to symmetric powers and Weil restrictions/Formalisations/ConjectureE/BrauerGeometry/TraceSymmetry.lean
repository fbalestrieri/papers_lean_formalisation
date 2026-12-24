import ConjectureE.BrauerGeometry.TraceDecomposition

/-! # Galois and permutation symmetries of the geometric Kummer decomposition -/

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

open ProjectiveSpace
open TopologicalSpace
variable {V : Scheme.{0}} {p : X ⟶ space k} {s : V ⟶ space k} {m d n : ℕ}

open RootTrace
namespace Configuration
open Symmetric.Ordered.Change
variable [Nonempty (Fin m)] (D : Symmetric.Ordered p s (Fin m))

theorem twice (f : X ⟶ Y) (g : Y ⟶ T) (x : H T n 2) :
    rootsPullback f n 2 (rootsPullback g n 2 x) = rootsPullback (f ≫ g) n 2 x :=
  DFunLike.congr_fun (rootsPullback_comp f g n 2).symm x

theorem structure_automorphism (p : X ⟶ space k) (σ : Gal(AlgebraicClosure k/k)) :
    scalarAutomorphism p σ ≫ geometricStructure p =
      geometricStructure p ≫ spec σ.toAlgHom.toRingHom := pullback.lift_snd ..

theorem member_galois (σ : Gal(AlgebraicClosure k/k)) (i : Fin m) :
    scalarAutomorphism (D.j ≫ D.b) σ ≫ member D i =
      member D i ≫ scalarAutomorphism p σ := by
  apply (geoSquare p).hom_ext
  · rw [Category.assoc,member_projection,← Category.assoc,Category.assoc (member D i),
      show scalarAutomorphism p σ ≫ geometricProjection p = geometricProjection p
        from scalarAutomorphism_projection ..,
      show scalarAutomorphism (D.j ≫ D.b) σ ≫ geometricProjection (D.j ≫ D.b) =
        geometricProjection _ from scalarAutomorphism_projection ..,member_projection]
  rw [Category.assoc,member_structure,structure_automorphism,Category.assoc (member D i),
    structure_automorphism,← Category.assoc,member_structure]

theorem member_action (g : Equiv.Perm (Fin m)) (i : Fin m) :
    (geo D).action g ≫ member D i = member D (g i) := (geo D).action_eval g i

theorem action_projection (g : Equiv.Perm (Fin m)) :
    (geo D).action g ≫ geometricProjection (D.j ≫ D.b) =
      geometricProjection (D.j ≫ D.b) ≫ D.action g :=
  Symmetric.Ordered.Change.action (D := D) (geoSquare p) (geoSquare s)
    (geoSquare (D.j ≫ D.b)) (geoSquare D.b) g

/-- Symmetry makes all components of an unordered class equal. -/
theorem equal_components [IsReduced D.U] [IsSeparated s]
    (hi : Function.Injective (fun a : Fin m → GeometricH2 p n =>
      ∑ i, rootsPullback (member D i) n 2 (a i)))
    (a : Fin m → GeometricH2 p n) (x : H V n 2)
    (ha : ∑ i, rootsPullback (member D i) n 2 (a i) =
      geomRestriction (D.j ≫ D.b) n (rootsPullback D.q n 2 x)) (g : Equiv.Perm (Fin m)) :
    a = a ∘ g.symm := by
  apply hi
  dsimp only [Function.comp_apply]
  rw [ha]
  have h : rootsPullback ((geo D).action g) n 2
      (geomRestriction (D.j ≫ D.b) n (rootsPullback D.q n 2 x)) =
      geomRestriction (D.j ≫ D.b) n (rootsPullback D.q n 2 x) := by
    change rootsPullback _ n 2 (rootsPullback (geometricProjection _) n 2 _) =
      rootsPullback (geometricProjection _) n 2 _
    rw [twice,twice,twice,action_projection,Category.assoc,D.action_q]
  rw [← h,← ha,map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp g (fun i => rootsPullback (member D i) n 2 (a (g.symm i))))
  apply Finset.sum_congr rfl
  intro i _
  rw [g.symm_apply_apply]
  exact (twice ((geo D).action g) (member D i) (a i)).trans
    (congrArg (fun f => rootsPullback f n 2 (a i)) (member_action D g i))

end Configuration

end
end ConjectureE.BrauerGeometry.Trace
