import ConjectureE.EtaleScheme.SchemeSections

/-! # The induced homomorphism on étale fundamental groups -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.EtaleScheme
open Infinitesimal Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 300000
set_option maxRecDepth 3500

variable {U D V X : Scheme.{0}} {Ω : Type} [Field Ω]

variable (r : V ⟶ U) {x : Spec (.of Ω) ⟶ V} {y : Spec (.of Ω) ⟶ U} (e : x ≫ r = y)

def Cover.over (C : Cover U) : Cover V :=
  ⟨pullback C.p r,pullback.snd C.p r⟩

def Cover.overMap {C B : Cover U} (f : C ⟶ B) : C.over r ⟶ B.over r :=
  ⟨pullback.lift (pullback.fst C.p r ≫ f.val) (pullback.snd C.p r)
    (by rw [Category.assoc,f.property,pullback.condition]),pullback.lift_snd ..⟩

def Cover.project (e : x ≫ r = y) (C : Cover U) :
    Points (C.over r) x ≃ Points C y where
  toFun z := ⟨z.val ≫ pullback.fst C.p r,by
    rw [Category.assoc,pullback.condition,← Category.assoc,show z.val ≫ pullback.snd C.p r = x
      from z.property,e]⟩
  invFun z := ⟨pullback.lift z.val x (z.property.trans e.symm),pullback.lift_snd ..⟩
  left_inv z := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst ..
    · exact (pullback.lift_snd ..).trans z.property.symm
  right_inv z := Subtype.ext (pullback.lift_fst ..)

theorem project_natural {C B : Cover U} (f : C ⟶ B) (z : Points (C.over r) x) :
    B.project r e (mapPoint (Cover.overMap r f) z) = mapPoint f (C.project r e z) := by
  apply Subtype.ext
  change (z.val ≫ pullback.lift _ _ _) ≫ pullback.fst B.p r =
    (z.val ≫ pullback.fst C.p r) ≫ f.val
  rw [Category.assoc,pullback.lift_fst,Category.assoc]

def baseAction (g : Fundamental x) (e : x ≫ r = y) (C : Cover U) : Equiv.Perm (Points C y) :=
  (C.project r e).permCongrHom (onFibre (C.over r) g)

theorem baseAction_project (g : Fundamental x) (C : Cover U) (z : Points (C.over r) x) :
    baseAction r g e C (C.project r e z) = C.project r e (onFibre (C.over r) g z) := by
  change C.project r e (onFibre (C.over r) g ((C.project r e).symm (C.project r e z))) = _
  rw [Equiv.symm_apply_apply]

theorem baseAction_natural (g : Fundamental x) {C B : Cover U} (f : C ⟶ B)
    (z : Points C y) :
    baseAction r g e B (mapPoint f z) = mapPoint f (baseAction r g e C z) := by
  obtain ⟨w,rfl⟩ := (C.project r e).surjective z
  rw [← project_natural,baseAction_project,baseAction_project,onFibre_naturality,project_natural]

def pushFundamental (e : x ≫ r = y) : Fundamental x →* Fundamental y where
  toFun g := NatIso.ofComponents (fun C => FintypeCat.equivEquivIso (baseAction r g e C))
    (fun f => FintypeCat.hom_ext _ _ fun z => baseAction_natural r e g f z)
  map_one' := by
    apply Iso.ext
    apply NatTrans.ext
    funext C
    apply FintypeCat.hom_ext
    intro z
    change baseAction r 1 e C z = z
    unfold baseAction
    rw [map_one,map_one]
    rfl
  map_mul' g h := by
    apply Iso.ext
    apply NatTrans.ext
    funext C
    apply FintypeCat.hom_ext
    intro z
    change baseAction r (g*h) e C z = baseAction r g e C (baseAction r h e C z)
    unfold baseAction
    rw [map_mul,map_mul]
    rfl

end
end ConjectureE.EtaleScheme
