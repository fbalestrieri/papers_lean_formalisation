import ConjectureE.SheafLift.PrincipalLifting
import ConjectureE.EtaleScheme.IntegralCovers

/-! # Torsors on smooth affine bases -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

theorem normal_embeddings {F L D : Type} [Field F] [Field L] [Field D]
    [Algebra F L] [Algebra F D] [Normal F L] (a b : L →ₐ[F] D) :
    ∃ g : L ≃ₐ[F] L, ∀ x, a (g x) = b x := by
  letI : Algebra L D := a.toRingHom.toAlgebra
  haveI : IsScalarTower F L D := IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm
  exact ⟨AlgEquiv.ofBijective (b.restrictNormal L) (Algebra.IsAlgebraic.algHom_bijective _),
    fun x => b.restrictNormal_commutes L x⟩

variable {k R B : Type} [Field k] [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.Etale R B]

theorem domain_at (p : space R ⟶ space k) [Smooth p]
    (V : (space R).Etale) (v : V.left) :
    ∃ (D : CommRingCat.{0}) (_ : IsDomain D) (_ : Algebra R D) (_ : Algebra.Etale R D)
      (j : test R D ⟶ V), v ∈ Set.range j.left := by
  obtain ⟨C,a,e,i,x,rfl⟩ := affine_at V v
  let f := (test R C).hom ≫ p
  haveI := etale_spec R C
  haveI : Smooth f := inferInstanceAs (Smooth (spec (algebraMap R C) ≫ p))
  haveI : QuasiCompact f := inferInstanceAs (QuasiCompact (spec (algebraMap R C) ≫ p))
  let S := (test R C).left
  obtain ⟨W,hw,_,_⟩ := EtaleScheme.integral_neighbourhood f
    (Ω := S.residueField x) (S.fromSpecResidueField x)
  obtain ⟨w,ew⟩ := hw (show x ∈ Set.range (S.fromSpecResidueField x) from
    ⟨IsLocalRing.closedPoint _,Scheme.fromSpecResidueField_apply _ _⟩)
  obtain ⟨D,g,_,y,hy⟩ := Scheme.exists_Spec_apply_eq w
  haveI : Nonempty (Spec D) := ⟨y⟩
  have hd := (affine_isIntegral_iff D).mp (isIntegral_of_isOpenImmersion g)
  obtain ⟨a',e',j,hj⟩ := present (U := test R C) (g ≫ W.ι)
  refine ⟨D,hd,a',e',j ≫ i,y,?_⟩
  change i.left (j.left y) = i.left x
  rw [hj,Scheme.Hom.comp_apply]
  exact congrArg i.left ((congrArg W.ι hy).trans ew)

omit [Algebra.Etale R B] in
theorem injective_over [IsDomain R] [IsDomain B] [Algebra.IsAlgebraic R B]
    {D : Type} [CommRing D] [IsDomain D] [Algebra R D] [Algebra.Etale R D]
    (a : B →ₐ[R] D) : Function.Injective a := by
  have hi : Function.Injective (algebraMap R D) :=
    Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  by_contra hn
  obtain ⟨r,hr,y,hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  apply hr
  apply hi
  rw [← a.commutes,hy,map_mul,hx,zero_mul,map_zero]

theorem torsor_of_action (p : space R ⟶ space k) [Smooth p]
    [IsDomain R] [IsDomain B] [Algebra.IsAlgebraic R B]
    {G : Type} [Group G] {U : (space R).Etale} (i : test R B ⟶ U) [Surjective i.left]
    (s : G → B →ₐ[R] B)
    (id : s 1 = AlgHom.id R B) (mul : ∀ g h, s (g*h) = (s g).comp (s h))
    (hov : ∀ g, arrow (s g) ≫ i = i) (inj : Function.Injective s)
    (trans : ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra R D] [Algebra.Etale R D]
      (a b : B →ₐ[R] D), arrow a ≫ i = arrow b ≫ i → ∃ g, a.comp (s g) = b) :
    Torsor i (fun g => arrow (s g)) := by
  refine ⟨inferInstance,by rw [id,arrow_id],fun g h => by rw [mul,arrow_comp],hov,?_,?_⟩
  · intro V ne a g h e
    obtain ⟨D,_,_,_,j,_⟩ := domain_at p V ne.some
    obtain ⟨x,hx⟩ := arrow_surjective (j ≫ a)
    have he := congrArg (fun m => j ≫ m) e
    change j ≫ a ≫ arrow (s g) = j ≫ a ≫ arrow (s h) at he
    rw [← Category.assoc,← Category.assoc,← hx,arrow_comp,arrow_comp] at he
    exact inj (AlgHom.ext (fun y => injective_over x (DFunLike.congr_fun (arrow_injective he) y)))
  intro V a b e v
  obtain ⟨D,_,_,_,j,w,hw⟩ := domain_at p V v
  obtain ⟨x,hx⟩ := arrow_surjective (j ≫ a)
  obtain ⟨y,hy⟩ := arrow_surjective (j ≫ b)
  obtain ⟨g,hg⟩ := trans D x y (by rw [hx,hy,Category.assoc,Category.assoc,e])
  exact ⟨_,j,w,hw,g,by rw [← Category.assoc,← hx,arrow_comp,hg,hy]⟩

end
end ConjectureE.SheafLift
