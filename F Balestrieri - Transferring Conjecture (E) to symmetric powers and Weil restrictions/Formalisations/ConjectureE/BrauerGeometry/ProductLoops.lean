import ConjectureE.GeometricCohomology.Jets.Products
import ConjectureE.GeometricCohomology.PushFundamental

/-! # Decomposing a diagonal loop into the two coordinate loops -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal EtaleScheme SheafLift
variable {k ι : Type} [Field k] {X V T U Y Z : Scheme.{0}}
    {p : X ⟶ space k} {s : T ⟶ space k} {π : ι → (T ⟶ X)}
    {t : space k ⟶ T} {x : space k ⟶ X}

open FundamentalGroup
open Path.Homotopic (prod)

theorem diagonal_loop {A : Type} [TopologicalSpace A] {a : A} (β : C(A × A,A))
    (f g h : C(A,A)) (hf : f a = a) (hg : g a = a) (hh : h a = a)
    (F : ∀ z, f z = β (z,z)) (G : ∀ z, g z = β (z,a)) (H : ∀ z, h z = β (a,z))
    (u : FundamentalGroup A a) :
    mapOfEq f hf u = mapOfEq g hg u * mapOfEq h hh u := by
  obtain ⟨γ,hγ⟩ := Quotient.exists_rep (toPath u)
  have he : fromPath (.mk γ) = u := hγ
  have hb : β (a,a) = a := (F a).symm.trans hf
  have step (c d : Path a a) (r : C(A,A)) (hr : r a = a)
      (e : ∀ s, r (γ s) = β (c s,d s)) :
      mapOfEq r hr u = mapOfEq β hb (fromPath (.mk (c.prod d))) := by
    rw [← he,mapOfEq_apply,mapOfEq_apply]
    apply congrArg fromPath
    apply congrArg Path.Homotopic.Quotient.mk
    exact Path.ext (funext e)
  rw [step γ γ f hf (fun s => F _),step γ (.refl _) g hg (fun s => G _),
    step (.refl _) γ h hh (fun s => H _),← map_mul]
  apply congrArg (mapOfEq β hb)
  let v : FundamentalGroup A a := fromPath (.mk γ)
  change fromPath (prod (toPath v) (toPath v)) = fromPath
    ((prod (.refl a) (toPath v)).trans (prod (toPath v) (.refl a)))
  rw [Path.Homotopic.comp_prod_eq_prod_comp]
  change fromPath (prod (toPath v) (toPath v)) =
    fromPath (prod (toPath (v * 1)) (toPath (1 * v)))
  rw [mul_one,one_mul]

end
end ConjectureE.BrauerGeometry.Ordered
