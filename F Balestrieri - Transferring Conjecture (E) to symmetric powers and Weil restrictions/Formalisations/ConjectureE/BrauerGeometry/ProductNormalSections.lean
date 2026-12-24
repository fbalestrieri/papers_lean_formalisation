import ConjectureE.CurveMap.NormalCurveCompletion

/-! # Integral sections on arbitrary opens of a normal integral scheme -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CurveMap ChowFiniteOrder
variable {k : Type} [Field k] {X V T U Y Z S : Scheme.{0}}

variable [IsIntegral S]

theorem generic_res {A B : S.Opens} [Nonempty A] [Nonempty B] (h : A ≤ B) (x : Γ(S,B)) :
    algebraMap Γ(S,A) S.functionField (S.presheaf.map (homOfLE h).op x) =
      algebraMap Γ(S,B) S.functionField x :=
  S.presheaf.germ_res_apply (homOfLE h) (genericPoint S)
    (((genericPoint_spec S).mem_open_set_iff A.isOpen).mpr (by simpa using ‹Nonempty A›)) x

/-- A rational function integral over the sections of any open of a normal
integral scheme is a section there, even when the open is not affine. -/
theorem normal_sections (h : NormalStalks S) (V : S.Opens) [Nonempty V]
    (x : S.functionField) (hx : _root_.IsIntegral Γ(S,V) x) :
    ∃ b : Γ(S,V), algebraMap Γ(S,V) S.functionField b = x := by
  choose A ha hm hl using fun z : V => exists_isAffineOpen_mem_and_subset z.property
  haveI ne (z : V) : Nonempty (A z) := ⟨z.val,hm z⟩
  have he (z : V) : ∃ b : Γ(S,A z), algebraMap Γ(S,A z) S.functionField b = x := by
    haveI := h.affine (A z) (ha z)
    haveI := functionField_isFractionRing_of_isAffineOpen S (A z) (ha z)
    letI : Algebra Γ(S,V) Γ(S,A z) := (S.presheaf.map (homOfLE (show A z ≤ V from hl z)).op).hom.toAlgebra
    haveI : IsScalarTower Γ(S,V) Γ(S,A z) S.functionField :=
      IsScalarTower.of_algebraMap_eq fun t => (generic_res (show A z ≤ V from hl z) t).symm
    exact IsIntegrallyClosed.algebraMap_eq_of_integral hx.tower_top
  choose b hb using he
  have hc : V ≤ ⨆ z, A z := fun z hz => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨z,hz⟩,hm _⟩
  have hg : TopCat.Presheaf.IsCompatible S.presheaf A b := by
    intro z w
    have ht (z : V) : genericPoint S ∈ A z :=
      ((genericPoint_spec S).mem_open_set_iff (A z).isOpen).mpr (by simpa using ne z)
    haveI : Nonempty (A z ⊓ A w : S.Opens) := ⟨genericPoint S,ht z,ht w⟩
    apply S.germToFunctionField_injective (A z ⊓ A w)
    exact ((generic_res (inf_le_left : A z ⊓ A w ≤ _) (b z)).trans (hb z)).trans
      ((generic_res (inf_le_right : A z ⊓ A w ≤ _) (b w)).trans (hb w)).symm
  obtain ⟨a,ha,_⟩ := S.sheaf.existsUnique_gluing' A V
    (fun z => homOfLE (show A z ≤ V from hl z)) hc b hg
  obtain ⟨z⟩ := ‹Nonempty V›
  refine ⟨a,(generic_res (show A z ≤ V from hl z) a).symm.trans ?_⟩
  exact (congrArg (algebraMap Γ(S,A z) S.functionField) (ha z)).trans (hb z)

theorem normal_closure_bijective (h : NormalStalks S)
    (V : S.Opens) [Nonempty V] (R : Type) [CommRing R] [Algebra R Γ(S,V)]
    [Algebra R S.functionField] [IsScalarTower R Γ(S,V) S.functionField] :
    Function.Bijective (IsScalarTower.toAlgHom R Γ(S,V) S.functionField).mapIntegralClosure := by
  let i := IsScalarTower.toAlgHom R Γ(S,V) S.functionField
  have hi : Function.Injective i := S.germToFunctionField_injective V
  refine ⟨fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e)),?_⟩
  rintro ⟨x,hx⟩
  change _root_.IsIntegral R x at hx
  obtain ⟨b,hb⟩ := normal_sections h V x hx.tower_top
  have e : i b = x := hb
  exact ⟨⟨b,(isIntegral_algHom_iff i hi).mp (e.symm ▸ hx)⟩,Subtype.ext e⟩

end
end ConjectureE.BrauerGeometry.Ordered
