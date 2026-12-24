import ConjectureE.SheafLift.EtaleResolution

/-! # Pointwise criteria for exactness of abelian étale sheaves -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry.EtaleBrauer
open ConjectureE.SheafLift

namespace Comparison

variable {X Y S T : Scheme.{0}}
    {U V W : X.Etale} {n m k r : ℕ}

variable {A B C D : Ab X}

theorem sec_ext {f g : A ⟶ B} (h : ∀ U, ∀ s, atTest f U s = atTest g U s) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  exact AddCommGrpCat.ext (h V.unop)

theorem sec_eq {f g : A ⟶ B} (h : f = g) (U : X.Etale) (s : Sec A U) :
    atTest f U s = atTest g U s := by rw [h]

theorem sec_mono {f : A ⟶ B} (hi : ∀ U, Function.Injective (atTest f U)) : Mono f := by
  constructor
  intro T x y e
  exact sec_ext fun U s => hi U (sec_eq e U s)

theorem sec_epi {f : A ⟶ B} (hs : ∀ U, Function.Surjective (atTest f U)) : Epi f := by
  constructor
  intro T x y e
  apply sec_ext
  intro U s
  obtain ⟨t,rfl⟩ := hs U s
  exact sec_eq e U t

theorem sec_factor {i : A ⟶ B} {f : D ⟶ B} (hi : ∀ U, Function.Injective (atTest i U))
    (h : ∀ U s, ∃ t, atTest i U t = atTest f U s) :
    ∃ g : D ⟶ A, g ≫ i = f := by
  choose t ht using h
  let g (U : X.Etale) : Sec D U →+ Sec A U :=
    { toFun := t U
      map_zero' := hi U (by rw [ht,map_zero,map_zero])
      map_add' s u := hi U (by rw [ht,map_add,map_add,ht,ht]) }
  refine ⟨⟨⟨fun V => AddCommGrpCat.ofHom (g V.unop),?_⟩⟩,sec_ext ht⟩
  intro V W a
  apply AddCommGrpCat.ext
  intro s
  apply hi W.unop
  change atTest i _ (t W.unop (res D a.unop s)) =
    atTest i _ (res A a.unop (t V.unop s))
  rw [ht,natural,natural,ht]

theorem sec_exact (S : ShortComplex (Ab X)) (hi : ∀ U, Function.Injective (atTest S.f U))
    (h : ∀ U s, atTest S.g U s = 0 → ∃ t, atTest S.f U t = s) : S.Exact := by
  haveI : Mono S.f := sec_mono hi
  have hf {D : Ab X} (f : D ⟶ S.X₂) (e : f ≫ S.g = 0) : ∃ g, g ≫ S.f = f :=
    sec_factor hi fun U s => h U _ (sec_eq e U s)
  apply ShortComplex.exact_of_f_is_kernel
  exact KernelFork.IsLimit.ofι _ _ (fun f e => (hf f e).choose)
    (fun f e => (hf f e).choose_spec)
    (fun f e m hm => (cancel_mono S.f).mp (hm.trans (hf f e).choose_spec.symm))

theorem sec_map_zero {f : A ⟶ B} {g : B ⟶ C}
    (h : ∀ U s, atTest g U (atTest f U s) = 0) : f ≫ g = 0 := sec_ext h

theorem sec_short_exact (S : ShortComplex (Ab X))
    (hi : ∀ U, Function.Injective (atTest S.f U))
    (h : ∀ U s, atTest S.g U s = 0 → ∃ t, atTest S.f U t = s)
    (hs : ∀ U, Function.Surjective (atTest S.g U)) :
    S.ShortExact where
  mono_f := sec_mono hi
  exact := sec_exact S hi h
  epi_g := sec_epi hs

end Comparison

end Jet.Analytification

end
end ConjectureE.GeometricCohomology
