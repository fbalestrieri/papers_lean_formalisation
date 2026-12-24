import ConjectureE.SheafLift.GeometricAbelian

/-! # Kummer vanishing and abelian representations with open kernel -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry EtaleBrauer KummerSequence ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift EtaleScheme
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {X Y S T U V P Q B : Scheme.{0}} {k K L Ω : Type} [Field k] [Field K] [Field L] [Field Ω]

/-- Vanishing of Kummer cohomology in degree one, for every positive modulus. -/
def FirstVanishes (X : Scheme.{0}) : Prop :=
  ∀ n : ℕ, 0 < n → Subsingleton (Sheaf.H.{0} (KummerSequence.rootsOfUnity X n) 1)

variable {η : space Ω ⟶ X} {G : Type*} [Group G]

theorem abelian_trivial [IsIntegral X] [IsAlgClosed Ω] [IsAlgClosed k] [CharZero k]
    (p : X ⟶ space k) [Smooth p] [QuasiCompact p] (h : FirstVanishes X)
    (ρ : Fundamental η →* G) (openKer : IsOpen (ρ.ker : Set (Fundamental η)))
    (comm : ∀ a b, ρ a * ρ b = ρ b * ρ a) : ρ = 1 := by
  letI : CommGroup ρ.range := { (inferInstance : Group ρ.range) with
    mul_comm := by
      intro a b
      obtain ⟨x,rfl⟩ := ρ.rangeRestrict_surjective a
      obtain ⟨y,rfl⟩ := ρ.rangeRestrict_surjective b
      exact Subtype.ext (comm x y) }
  haveI := Cyclic.finite_image p ρ.rangeRestrict (by rwa [MonoidHom.ker_rangeRestrict])
  haveI : Finite ρ.range := Finite.of_surjective
    (fun x : ρ.rangeRestrict.range => x.val) (fun y => ⟨⟨y,ρ.rangeRestrict_surjective y⟩,rfl⟩)
  rcases subsingleton_or_nontrivial ρ.range with hρ|hρ
  · exact MonoidHom.ext fun g => congrArg Subtype.val (hρ.elim (ρ.rangeRestrict g) 1)
  obtain ⟨n,hn,χ,y,hy⟩ := Cyclic.character_exists (G := ρ.range)
  let f := χ.comp ρ.rangeRestrict
  have hk : ρ.ker ≤ f.ker := by
    intro g hg
    rw [← ρ.ker_rangeRestrict,MonoidHom.mem_ker] at hg
    rw [MonoidHom.mem_ker,show f g = χ (ρ.rangeRestrict g) from rfl,hg,map_one]
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  have e := Cyclic.no_character p hζ (h n (NeZero.pos n)) f (Subgroup.isOpen_mono hk openKer)
  obtain ⟨g,rfl⟩ := ρ.rangeRestrict_surjective y
  exact (hy (DFunLike.congr_fun e g)).elim

end
end ConjectureE.Symmetric
