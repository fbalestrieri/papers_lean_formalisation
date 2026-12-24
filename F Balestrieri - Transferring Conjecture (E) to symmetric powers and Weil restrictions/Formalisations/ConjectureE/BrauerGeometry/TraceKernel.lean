import ConjectureE.BrauerGeometry.TraceArithmeticUnits

/-! # Arithmetic kernel in degree two on separated smooth varieties -/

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

open RootTrace
variable [CharZero k] (p : X ⟶ space k)

variable {n : ℕ} [GeometricallyIntegral p] [IsSeparated p]

theorem constant_member (q : Y ⟶ space k) [IsProper q] [GeometricallyIntegral q]
    (i : X ⟶ Y) [LocallyOfFiniteType (i ≫ q)] [IsSeparated (i ≫ q)]
    [GeometricallyIntegral (i ≫ q)] (hz : FirstZeros (i ≫ q)) (L : Level k) :
    Function.Bijective (memberMap q n i L).coeff := by
  let f := extensionStructure L q
  let g := extensionStructure L (i ≫ q)
  let a := LocalBaseChange.map L i q
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  haveI : IsProper f := inferInstanceAs (IsProper (pullback.snd q (fieldExtensionMap L)))
  haveI : GeometricallyIntegral f :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd q (fieldExtensionMap L)))
  haveI : GeometricallyIntegral g :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd (i ≫ q) (fieldExtensionMap L)))
  haveI : AlgebraicGeometry.IsIntegral (scalarExtension L (i ≫ q)) :=
    GeometricallyIntegral.isIntegral_of_subsingleton g
  haveI : Nonempty (⊤ : (scalarExtension L (i ≫ q)).Opens) := by simp
  have he (t : L) : a.appTop.hom (scalar f t) = scalar g t := by
    change (((Scheme.ΓSpecIso (.of L)).inv ≫ f.appTop) ≫ a.appTop).hom t = _
    rw [Category.assoc,← Scheme.Hom.comp_appTop,show a ≫ f = g from LocalBaseChange.map_structure ..]
  have hi : Function.Injective a.appTop.hom := by
    intro x y h
    obtain ⟨x,rfl⟩ := (scalar_bijective f).2 x
    obtain ⟨y,rfl⟩ := (scalar_bijective f).2 y
    rw [he,he] at h
    exact congrArg (scalar f) ((scalar g).injective h)
  refine ⟨root_injective n i _ _ hi,fun x => ?_⟩
  obtain ⟨u,hu⟩ := (units_level _ hz L).2 (rootUnit n x)
  refine root_from_unit n i _ _ hi x (Units.map (scalar f).toMonoidHom u) ?_
  exact (Units.ext (he u.val)).trans hu

/-- Without properness, vanishing of every geometric first Kummer group
still forces the arithmetic kernel to come from the ground field. -/
theorem arithmetic_kernel [Smooth p] [QuasiCompact p] (hn : 0 < n) (hz : FirstZeros p) :
    (geomRestriction p n).ker ≤ (rootsPullback p n 2).range := by
  intro v hv
  let f := 𝟙 (space k)
  have e : p ≫ f = p := Category.comp_id _
  haveI : GeometricallyIntegral f := geometric_integral_id _
  haveI : Smooth (p ≫ f) := by rw [e]; infer_instance
  haveI : GeometricallyIntegral (p ≫ f) := by rw [e]; infer_instance
  haveI : IsSeparated (p ≫ f) := by rw [e]; infer_instance
  haveI : QuasiCompact (p ≫ f) := by rw [e]; infer_instance
  have hy : FirstZeros (p ≫ f) := by rw [e]; exact hz
  refine finite_level_descent f n p (constant_member _ _ hy)
    (ChartAt.finite_representative hn) (ChartAt.finite_equality hn) (ChartAt.finite_equality hn)
    (ChartAt.first_dies hn (point_first k n)) (ChartAt.first_dies hn (hy n hn)) v 0 ?_
  rw [AddSubgroup.coe_zero,map_zero,e]
  exact (AddMonoidHom.mem_ker.mp hv).symm

end
end ConjectureE.BrauerGeometry.Trace
