import ConjectureE.SheafLift.UnitChart

/-! # Zariski local triviality of classes in étale H¹ of the sheaf of units -/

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

variable {X : Scheme.{0}} {U V R : X.Etale} {A : Ab X}

def openTest (O : X.Opens) : X.Etale :=
  MorphismProperty.Over.mk ⊤ O.ι (inferInstance : Etale O.ι)

abbrev toTop (U : X.Etale) : U ⟶ Brauer.topTest X := (Brauer.terminalTest X).from U
abbrev onTest (z : global A) (U : X.Etale) := res A (toTop U) z
theorem onTest_res (z : global A) (l : V ⟶ U) : res A l (onTest z U) = onTest z V := by
  rw [onTest,res_comp]
  exact congrArg (fun m => res A m z) ((Brauer.terminalTest _).hom_ext _ _)

theorem open_lift (a : R ⟶ U) (b : V ⟶ U) [IsOpenImmersion b.left]
    (h : Set.range a.left ⊆ Set.range b.left) :
    ∃ c : R ⟶ V, c ≫ b = a := by
  let c := IsOpenImmersion.lift b.left a.left h
  have he : c ≫ b.left = a.left := IsOpenImmersion.lift_fac ..
  have hc : c ≫ V.hom = R.hom := by
    rw [← MorphismProperty.Over.w b,← Category.assoc,he,MorphismProperty.Over.w]
  exact ⟨MorphismProperty.Over.homMk c hc,MorphismProperty.Over.Hom.ext he⟩

theorem over_open {O : X.Opens} (a : R ⟶ openTest O) (b : R ⟶ openTest O) : a = b := by
  apply MorphismProperty.Over.Hom.ext
  exact (cancel_mono O.ι).mp ((MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm)

theorem image_cover (R : X.Etale) :
    ∃ (W : X.Opens) (l : R ⟶ openTest W), Surjective l.left ∧ (W : Set X) = Set.range R.hom := by
  let W : X.Opens := ⟨Set.range R.hom,R.hom.isOpenMap.isOpen_range⟩
  have h : Set.range R.hom ⊆ Set.range W.ι := by rw [W.range_ι]; exact le_rfl
  let l := IsOpenImmersion.lift W.ι R.hom h
  have he : l ≫ W.ι = R.hom := IsOpenImmersion.lift_fac ..
  refine ⟨W,MorphismProperty.Over.homMk l he,⟨fun y => ?_⟩,rfl⟩
  obtain ⟨x,hx⟩ := (show W.ι y ∈ Set.range R.hom from y.2)
  exact ⟨x,W.ι.isOpenEmbedding.injective ((congrArg (fun m => m x) he).trans hx)⟩

theorem unit_basic {T : Scheme.{0}} (b : Γ(T,⊤)) :
    IsUnit ((T.basicOpen b).ι.appTop.hom b) := by
  let O := T.basicOpen b
  apply RingedSpace.isUnit_of_isUnit_germ O.toScheme.toLocallyRingedSpace.toRingedSpace
  intro x _
  apply (Scheme.mem_basicOpen_top _ _ _).mp
  change x ∈ O.toScheme.basicOpen (O.ι.app ⊤ b)
  rw [← Scheme.Hom.preimage_basicOpen]
  exact x.2

namespace UnitChart

theorem adjusted (l : V ⟶ U) (x : Sec (mid (multiplicativeGroup X)) V)
    (d : Γ((pullback l l).left,⊤)ˣ)
    (hd : unit (pullback l l) d = res _ (pullback.snd l l) x - res _ (pullback.fst l l) x)
    (b : Γ(V.left,⊤))
    (hb : (ringMap (pullback.snd l l)).hom b = (ringMap (pullback.fst l l)).hom b * d.val)
    (f : R ⟶ V) (w : Γ(R.left,⊤)ˣ) (hw : w.val = (ringMap f).hom b)
    {T : X.Etale} (a c : T ⟶ R) (he : (a ≫ f) ≫ l = (c ≫ f) ≫ l) :
    res _ a (res _ f x - unit R w) = res _ c (res _ f x - unit R w) := by
  let r := pullback.lift (a ≫ f) (c ≫ f) he
  have h₁ := ring_comp r (pullback.fst l l) a f (pullback.lift_fst ..)
  have h₂ := ring_comp r (pullback.snd l l) c f (pullback.lift_snd ..)
  have e : Units.map c.left.appTop.hom.toMonoidHom w = Units.map a.left.appTop.hom.toMonoidHom w *
      Units.map r.left.appTop.hom.toMonoidHom d := by
    apply Units.ext
    change (ringMap c).hom w.val = (ringMap a).hom w.val * (ringMap r).hom d.val
    rw [hw]
    change (ringMap f ≫ ringMap c).hom b = (ringMap f ≫ ringMap a).hom b * _
    rw [← h₁,← h₂]
    exact (congrArg (ringMap r).hom hb).trans (map_mul _ _ _)
  have h := congrArg (res (mid (multiplicativeGroup X)) r) hd
  rw [map_sub,res_comp,res_comp,show r ≫ pullback.snd l l = c ≫ f from pullback.lift_snd ..,
    show r ≫ pullback.fst l l = a ≫ f from pullback.lift_fst ..,unit_res] at h
  rw [map_sub,map_sub,res_comp,res_comp,unit_res,unit_res,e,unit_mul,h]
  abel

theorem trivial_near (z : global (nextObj (multiplicativeGroup X))) (t : X) :
    ∃ (W : X.Opens) (_ : t ∈ W) (x : Sec (mid (multiplicativeGroup X)) (openTest W)),
      atTest (proj (multiplicativeGroup X)) _ x = onTest z (openTest W) := by
  obtain ⟨_,⟨O,hO,rfl⟩,ht,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ t)
    isOpen_univ
  let U := openTest O
  haveI : IsAffine U.left := hO
  obtain ⟨V,l,x,hV,_,hl,hx⟩ := sheafEpi_singleAffineCover (proj (multiplicativeGroup X)) (onTest z U)
  have he : atTest (proj (multiplicativeGroup X)) V x = res _ l (onTest z U) := hx
  obtain ⟨d,hd⟩ := datum l x _ he
  let u : U.left := ⟨t,ht⟩
  obtain ⟨v,hv⟩ := l.left.surjective u
  obtain ⟨b,hb,hb'⟩ := pointed l x d hd v
  let B := V.left.basicOpen b
  let R : X.Etale := MorphismProperty.Over.mk ⊤ (B.ι ≫ V.hom) (inferInstance : Etale (B.ι ≫ V.hom))
  let f : R ⟶ V := MorphismProperty.Over.homMk B.ι rfl
  let w : Γ(R.left,⊤)ˣ := (unit_basic b).unit
  have hw : w.val = (ringMap f).hom b := (unit_basic b).unit_spec
  obtain ⟨W,j,hj,hW⟩ := image_cover R
  have tw : t ∈ W := by
    change t ∈ (W : Set X)
    rw [hW]
    have h : V.hom v = t := by
      rw [← MorphismProperty.Over.w l,Scheme.Hom.comp_apply]
      exact congrArg U.hom hv
    exact ⟨⟨v,hb⟩,h⟩
  obtain ⟨y,hy⟩ := descend j (res _ f x - unit R w) (by
    intro T a c _
    apply adjusted l x d hd b hb' f w hw
    exact over_open _ _)
  refine ⟨W,tw,y,res_injective _ j ?_⟩
  rw [← natural,hy,map_sub,natural,he,onTest_res]
  rw [unit,proj_zero,sub_zero,onTest_res,onTest_res]

end UnitChart

end
end ConjectureE.SheafLift
