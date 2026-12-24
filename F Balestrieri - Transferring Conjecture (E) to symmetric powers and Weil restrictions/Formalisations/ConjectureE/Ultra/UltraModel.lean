import ConjectureE.Ultra.UltraTransfer
import ConjectureE.Ultra.UltraValuation
import ConjectureE.Ultra.UltraFiniteFields
import ConjectureE.Hensel.HenselGeneric

/-! # Uniform cyclic tests over varying local fields -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

/-- A sequence of valuation rings and residue fields on which a
given field automorphism acts compatibly. -/
structure Model {K L : Type} [Field K] [Field L] [Algebra K L] (s : L ≃ₐ[K] L) where
  A : Type
  B : Type
  F : Type
  G : Type
  [ringA : CommRing A]
  [dom : IsDomain A]
  [val : ValuationRing A]
  [alg : Algebra A K]
  [frac : IsFractionRing A K]
  [ringB : CommRing B]
  [hens : HenselianLocalRing B]
  [fieldF : Field F]
  [fieldG : Field G]
  [finiteG : Finite G]
  [ext : Algebra F G]
  j : A →+* B
  a : A →+* F
  π : B →+* G
  hp : Function.Surjective π
  red : π.comp j = (algebraMap F G).comp a
  σ : B →+* B
  fixed : σ.comp j = j
  τ : G →ₐ[F] G
  e : π.comp σ = τ.toRingHom.comp π
  v : B →+* L
  ev : v.comp j = (algebraMap K L).comp (algebraMap A K)
  es : v.comp σ = s.toAlgHom.toRingHom.comp v

attribute [instance] Model.ringA Model.dom Model.val Model.alg Model.frac
  Model.ringB Model.hens Model.fieldF Model.fieldG Model.finiteG Model.ext

namespace Model
variable {K L : Type} [Field K] [Field L] [Algebra K L] {s : L ≃ₐ[K] L} (M : Model s)

def Contains (x : K) : Prop := x ∈ (algebraMap M.A K).range

def degree : ℕ := Module.finrank M.F M.G

end Model

variable {ι k : Type} [Field k] (U : Ultrafilter ι)
    {X W : Scheme.{0}} [IsAffine W]
    {K L : ι → Type} [∀ i, Field (K i)] [∀ i, Field (L i)]
    [∀ i, Algebra (K i) (L i)]

/-- On a proper scheme, cyclic tests on a fixed chart succeed
almost everywhere when the residue extensions become divisible
by every fixed positive degree. -/
theorem eventual_soluble (p : X ⟶ space k) [IsProper p]
    (D : CyclicDiagram X) (u : W ⟶ X) [IsOpenImmersion u]
    (j : ∀ i, k →+* K i) (x : ∀ i, space (K i) ⟶ W) (σ : ∀ i, L i ≃ₐ[K i] L i)
    (hx : ∀ i, x i ≫ u ≫ p = spec (j i))
    (M : ∀ i, Model (σ i))
    (hint : ∀ t, ∀ᶠ i in U, (M i).Contains (j i t))
    (hd : ∀ m : ℕ, ∀ᶠ i in U, m.factorial ∣ (M i).degree) :
    ∀ᶠ i in U, D.Soluble (x i ≫ u) (σ i) := by
  let A := fun i => (M i).A
  let B := fun i => (M i).B
  let F := fun i => (M i).F
  let G := fun i => (M i).G
  letI : Algebra (Product U A) (Product U K) :=
    (map U (fun i => algebraMap (A i) (K i))).toAlgebra
  haveI : IsFractionRing (Product U A) (Product U K) := fraction U A K rfl
  letI : Algebra (Product U F) (Product U G) :=
    (map U (fun i => algebraMap (F i) (G i))).toAlgebra
  obtain ⟨c⟩ := contains_closure U F G rfl hd
  obtain ⟨b,hb⟩ := integral_base U A K j hint
  let τ : Product U G →ₐ[Product U F] Product U G :=
    { map U (fun i => (M i).τ.toRingHom) with
      commutes' := fun t => by
        obtain ⟨w,rfl⟩ := onto U F t
        exact congrArg (mk U G) (funext fun i => (M i).τ.commutes (w i)) }
  have hp : (limitPoint U x ≫ u) ≫ p = spec ((algebraMap (Product U A) (Product U K)).comp b) := by
    rw [Category.assoc,limit_over U x (u ≫ p) j hx,← hb]
    rfl
  obtain ⟨y,z,hy,hz,hg⟩ := Hensel.generic_pair p D (limitPoint U x ≫ u) b hp
    (map U fun i => (M i).j) (map U fun i => (M i).a) (map U fun i => (M i).π)
    (map_onto U _ (fun i => (M i).hp))
    (by
      change _ = (map U (fun i => algebraMap (F i) (G i))).comp _
      rw [map_comp,map_comp]
      exact congrArg (map U) (funext fun i => (M i).red))
    (map U fun i => (M i).σ)
    (by rw [map_comp]; exact congrArg (map U) (funext fun i => (M i).fixed)) τ
    (by
      change _ = (map U (fun i => (M i).τ.toRingHom)).comp _
      rw [map_comp,map_comp]
      exact congrArg (map U) (funext fun i => (M i).e)) c
    (map U fun i => (M i).v) (map U fun i => algebraMap (K i) (L i))
    (map U fun i => (σ i).toAlgHom.toRingHom)
    (by
      change _ = RingHom.comp _ (map U (fun i => algebraMap (A i) (K i)))
      rw [map_comp,map_comp]
      exact congrArg (map U) (funext fun i => (M i).ev))
    (by rw [map_comp,map_comp]; exact congrArg (map U) (funext fun i => (M i).es))
  exact transfer_diagram U p D u j x σ hx y z hy hz hg

end
end ConjectureE.Ultra
