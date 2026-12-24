import Transfer.WeilKummerSplit
import Transfer.WeilExteriorExtension

/-! # Brauer generation for a product over a number field

The geometric decomposition is Galois equivariant, so the individual
components of an arithmetic class lift at a common higher Kummer level.
Their sum has the same Brauer image modulo constants.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Weil.SchemeProduct
open SheafLift SheafLift.Third SheafLift.RootTrace Infinitesimal Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {I k : Type} [Field k] [NumberField k] {X : I → Scheme.{0}} {Y : Scheme.{0}}
    {p : ∀ i, X i ⟶ space k} {q : Y ⟶ space k} (D : SchemeProduct p q) {n : ℕ}

local notation "F" => AlgebraicClosure k

/-- Pullback by an individual projection modulo constant Brauer classes. -/
def pullModulo (i : I) : ModuloConstants (p i) →+ ModuloConstants q :=
  QuotientAddGroup.map (Br₀ (p i)) (Br₀ q) (brauerPullback (D.proj i).val) (by
    rintro a ⟨b,rfl⟩
    refine ⟨b,?_⟩
    rw [← AddMonoidHom.comp_apply,← brauerPullback_comp,(D.proj i).property])

omit [NumberField k] in
theorem proj_equivariant (g : Gal(F/k)) (i : I) :
    scalarAutomorphism q g ≫ ((D.scalar F).proj i).val = ((D.scalar F).proj i).val ≫ scalarAutomorphism (p i) g := by
  have he : ((D.scalar F).proj i).val ≫ extensionProjection F (p i) = extensionProjection F q ≫ (D.proj i).val :=
    D.scalar_proj F i
  have hs : ((D.scalar F).proj i).val ≫ extensionStructure F (p i) = extensionStructure F q :=
    ((D.scalar F).proj i).property
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ extensionProjection F (p i) = (_ ≫ _) ≫ extensionProjection F (p i)
    rw [Category.assoc,he,scalarAutomorphism_projection_assoc,Category.assoc,
      scalarAutomorphism_projection,he]
  · change (_ ≫ _) ≫ extensionStructure F (p i) = (_ ≫ _) ≫ extensionStructure F (p i)
    rw [Category.assoc,hs,Adic.scalar_structure,Category.assoc,Adic.scalar_structure,
      ← Category.assoc,hs]

variable [Fintype I]

def brauerSum : (∀ i, ModuloConstants (p i)) →+ ModuloConstants q where
  toFun x := ∑ i, D.pullModulo i (x i)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- Over the algebraic closure, a class of the product is determined by
its components. The same calculation gives vanishing in degree one. -/
theorem geometric (hp : ∀ i, Variety (p i)) (hn : 0 < n) (hz : ∀ i, FirstZero (p i) n) :
    FirstZero q n ∧ Function.Bijective (fun u : ∀ i, GeometricH2 (p i) n =>
      ∑ i, rootsPullback ((D.scalar F).proj i).val n 2 (u i)) := by
  let B (i : I) := Over.mk (ZeroCycle.structureMap F (p i))
  have hv (i : I) : Variety (B i).hom :=
    ProjectiveSpace.variety_extension (p i) (hp i) (fieldExtensionMap F)
  have hh (i : I) : Subsingleton (H (B i).left n 1) := hz i
  have t := Kummer.fan (Kummer.closureEmbedding k) B (D.scalar F).fan
    (D.scalar F).isLimit hv hn hh
  exact t

omit [NumberField k] in
theorem component_fixed
    (hinj : Function.Injective (fun u : ∀ i, GeometricH2 (p i) n =>
      ∑ i, rootsPullback ((D.scalar F).proj i).val n 2 (u i)))
    (u : ∀ i, GeometricH2 (p i) n) (y : H Y n 2)
    (hu : ∑ i, rootsPullback ((D.scalar F).proj i).val n 2 (u i) = geomRestriction q n y)
    (i : I) : u i ∈ invariantH2 (p i) n := by
  intro g
  have he : (fun i => rootsPullback (scalarAutomorphism (p i) g) n 2 (u i)) = u := by
    apply hinj
    dsimp only
    rw [hu]
    refine Eq.trans ?_ (rootsGaloisAction_fixes_restriction q n 2 g y)
    change _ = rootsPullback (scalarAutomorphism q g) n 2 (geomRestriction q n y)
    rw [← hu,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    refine (Kummer.pull_comp ((D.scalar F).proj l).val (scalarAutomorphism (p l) g) (u l)).trans ?_
    refine Eq.trans ?_ (Kummer.pull_comp (scalarAutomorphism q g) ((D.scalar F).proj l).val (u l)).symm
    exact congrArg (fun f => rootsPullback f n 2 (u l)) (D.proj_equivariant g l).symm
  exact congrFun he i

theorem arithmetic_sum (hp : ∀ i, Variety (p i)) (hn : 0 < n)
    (hz : ∀ i, FirstZero (p i) n) (y : H Y n 2) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (e : n ∣ m) (x : ∀ i, H (X i) m 2),
      geomRestriction q m (∑ i, rootsPullback (D.proj i).val m 2 (x i)) =
        geomRestriction q m (increase e y) := by
  obtain ⟨_,hinj,hsur⟩ := D.geometric hp hn hz
  obtain ⟨u,hu⟩ := hsur (geomRestriction q n y)
  have hl (i : I) : HasArithmeticLift (p i) n (u i) := by
    haveI := (hp i).smooth
    haveI := (hp i).proper _
    haveI := (hp i).geometricallyIntegral
    exact invariant_lift (p i) hn (hz i) ⟨u i,D.component_fixed hinj u y hu i⟩
  choose d hd he v hv using hl
  let m := n * ∏ i, d i
  have hm : 0 < m := Nat.mul_pos hn (Finset.prod_pos fun i _ => hd i)
  have h : n ∣ m := dvd_mul_right _ _
  have md (i) : d i ∣ m := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) _
  refine ⟨m,hm,h,fun i => increase (md i) (v i),?_⟩
  have hg : geomRestriction q m (increase h y) = increase h (geomRestriction q n y) :=
    increase_pull _ h y
  dsimp only at hu
  rw [hg,← hu,ConjectureE.Weil.increase_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh : ((D.scalar F).proj i).val ≫ extensionProjection F (p i) = extensionProjection F q ≫ (D.proj i).val :=
    D.scalar_proj F i
  change rootsPullback (extensionProjection F q) m 2 _ = _
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,← hh,rootsPullback_comp,
    AddMonoidHom.comp_apply,increase_pull]
  change rootsPullback ((D.scalar F).proj i).val m 2 (increase _ (geomRestriction (p i) _ (v i))) = _
  rw [hv,increase_comp,increase_pull]
  rfl

theorem brauerSum_surjective (hp : ∀ i, Variety (p i)) (hq : Variety q)
    (hz : ∀ i, ∀ n : ℕ, 0 < n → FirstZero (p i) n) :
    Function.Surjective D.brauerSum := by
  intro b
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (Br₀ q) b
  obtain ⟨n,hn,hz'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (Brauer.torsion z)
  obtain ⟨y,hy⟩ := kummer_lift_of_charZero Y n q hn z hz'
  have he : kummerBrauer Y n hn y = z := Subtype.ext hy
  obtain ⟨m,hm,e,x,hx⟩ := D.arithmetic_sum hp hn (fun i => hz i n hn) y
  have h := Kummer.modulo_eq q hq hm (D.geometric hp hm (fun i => hz i m hm)).1 _ _ hx
  rw [increase_brauer e hn hm,he,map_sum,map_sum] at h
  refine ⟨fun i => modConstants (p i) (kummerBrauer (X i) m hm (x i)),Eq.trans ?_ h⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← kummerBrauer_natural]
  rfl

end
end ConjectureE.Transfer.Weil.SchemeProduct
