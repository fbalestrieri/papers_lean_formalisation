import ConjectureE.SheafLift.SpreadAlgebra

/-! # Spreading a morphism between affine schemes over a finite extension -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] [CharZero k] {A D : Type} [CommRing A] [CommRing D]
    {E F : Level k}

abbrev toOmega (E : Level k) := spec (algebraMap E (AlgebraicClosure k))
abbrev descendSpec (h : E ≤ F) := spec (embedding h).toRingHom

theorem factor_range {B : Type} [CommRing B]
    (j : B →+* D) (hj : Function.Injective j) (f : A →+* D)
    (h : ∀ a, f a ∈ j.range) : ∃ t : A →+* B, j.comp t = f := by
  let e := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ hxy => hj (congrArg Subtype.val hxy),j.rangeRestrict_surjective⟩
  let u := f.codRestrict j.range h
  exact ⟨e.symm.toRingHom.comp u,RingHom.ext (fun a =>
    congrArg Subtype.val (e.apply_symm_apply (u a)))⟩

theorem spread_relative [Algebra E A] [Algebra.FiniteType E A]
    [Algebra (AlgebraicClosure k) D] [Algebra.FiniteType (AlgebraicClosure k) D]
    (f : A →+* D)
    (he : f.comp (algebraMap E A) =
      (algebraMap (AlgebraicClosure k) D).comp (algebraMap E (AlgebraicClosure k))) :
    ∃ (F : Level k) (h : E ≤ F) (B : CommRingCat.{0}) (j : space D ⟶ Spec B)
      (b : Spec B ⟶ space F) (r : Spec B ⟶ space A),
      IsPullback j (spec (algebraMap (AlgebraicClosure k) D)) b (toOmega F) ∧
      j ≫ r = spec f ∧ r ≫ spec (algebraMap E A) = b ≫ descendSpec h := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := E) (A := A)
  obtain ⟨F,u,B,j,b,hj,hsub,hpb⟩ := spread_ring E (f '' (s : Set A)) (s.finite_toSet.image f)
  have hc : j.comp b = (algebraMap (AlgebraicClosure k) D).comp
      (algebraMap F (AlgebraicClosure k)) := by
    have H := hpb.w
    rw [spec_comp,spec_comp] at H
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective H)
  have ee : j.comp (b.comp (embedding u).toRingHom) = f.comp (algebraMap E A) := by
    rw [← RingHom.comp_assoc,hc,he]; rfl
  have H (a : A) : f a ∈ j.range := by
    have h : a ∈ Algebra.adjoin E (s : Set A) := by rw [hs]; exact Algebra.mem_top
    induction h using Algebra.adjoin_induction with
    | mem x hx => exact hsub ⟨x,hx,rfl⟩
    | algebraMap x => exact ⟨_,DFunLike.congr_fun ee x⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  obtain ⟨r,hr⟩ := factor_range j hj f H
  refine ⟨F,u,B,spec j,spec b,spec r,hpb,by rw [spec_comp,hr],?_⟩
  rw [descendSpec,spec_comp,spec_comp]
  apply congrArg spec
  apply RingHom.ext
  intro x
  apply hj
  rw [← RingHom.comp_apply,← RingHom.comp_apply,← RingHom.comp_assoc,hr,ee]

theorem spread_spectra {A D : CommRingCat.{0}} (a : Spec A ⟶ space E)
    (d : Spec D ⟶ space (AlgebraicClosure k)) [LocallyOfFiniteType a] [LocallyOfFiniteType d]
    (i : Spec D ⟶ Spec A) (hi : i ≫ a = d ≫ toOmega E) :
    ∃ (F : Level k) (h : E ≤ F) (B : CommRingCat.{0}) (j : Spec D ⟶ Spec B)
      (b : Spec B ⟶ space F) (r : Spec B ⟶ Spec A),
      IsPullback j d b (toOmega F) ∧ j ≫ r = i ∧ r ≫ a = b ≫ descendSpec h := by
  letI : Algebra E A := (Spec.preimage a).hom.toAlgebra
  letI : Algebra (AlgebraicClosure k) D := (Spec.preimage d).hom.toAlgebra
  haveI : Algebra.FiniteType E A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := Spec.preimage a)).mp
      (by rw [Spec.map_preimage]; infer_instance))
  haveI : Algebra.FiniteType (AlgebraicClosure k) D := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := Spec.preimage d)).mp
      (by rw [Spec.map_preimage]; infer_instance))
  let f := (Spec.preimage i).hom
  have ha : spec (algebraMap E A) = a := Spec.map_preimage _
  have hd : spec (algebraMap (AlgebraicClosure k) D) = d := Spec.map_preimage _
  have hf : spec f = i := Spec.map_preimage _
  have he : spec (f.comp (algebraMap E A)) =
      spec ((algebraMap (AlgebraicClosure k) D).comp (algebraMap E (AlgebraicClosure k))) := by
    rw [← spec_comp,← spec_comp,hf,ha,hd]; exact hi
  have H := spread_relative (E := E) f (congrArg CommRingCat.Hom.hom (Spec.map_injective he))
  rwa [hf,ha,hd] at H

theorem spread_affine {S T : Scheme.{0}} [IsAffine S] [IsAffine T]
    (s : S ⟶ space E) (t : T ⟶ space (AlgebraicClosure k))
    [LocallyOfFiniteType s] [LocallyOfFiniteType t] (i : T ⟶ S) (hi : i ≫ s = t ≫ toOmega E) :
    ∃ (F : Level k) (h : E ≤ F) (B : CommRingCat.{0}) (j : T ⟶ Spec B)
      (b : Spec B ⟶ space F) (r : Spec B ⟶ S),
      IsPullback j t b (toOmega F) ∧ j ≫ r = i ∧ r ≫ s = b ≫ descendSpec h := by
  obtain ⟨F,u,B,j,b,r,hpb,hj,hr⟩ := spread_spectra (S.isoSpec.inv ≫ s) (T.isoSpec.inv ≫ t)
    (T.isoSpec.inv ≫ i ≫ S.isoSpec.hom) (by simp [hi])
  refine ⟨F,u,B,T.isoSpec.hom ≫ j,b,r ≫ S.isoSpec.inv,?_,?_,by rw [Category.assoc,hr]⟩
  · have H := hpb.of_iso T.isoSpec.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (fst' := T.isoSpec.hom ≫ j) (snd' := t) (f' := b) (g' := toOmega F)
      (by simp) (by simp) (by simp) (by simp)
    exact H
  · rw [Category.assoc,← Category.assoc j,hj]
    simp

end
end ConjectureE.SheafLift
