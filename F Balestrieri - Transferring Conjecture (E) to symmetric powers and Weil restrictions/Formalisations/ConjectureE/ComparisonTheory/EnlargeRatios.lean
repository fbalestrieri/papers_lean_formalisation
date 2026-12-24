import ConjectureE.ComparisonTheory.EnlargeBoxes

/-! # The Segre sections on a product of projective schemes -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.ComparisonTheory.Enlarge
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open ProjectiveSpace ConjectureEGeometry ConjectureEGeometry.AuxiliaryProduct SymmetricPowerCharts
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {X Y S T : Scheme.{0}} {m n d r : ℕ}

variable (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    (j : X ⟶ Proj (projGrading k m)) (b : Y ⟶ Proj (projGrading k n))

local notation "I" => Fin (m+1) × Fin (n+1)
local notation "Z" => pullback p q

def box (i : I) : Boxes j b :=
  (linearChart (standardForm k i.1) j,linearChart (standardForm k i.2) b)

abbrev patchAt (i : I) := rectangle p q j b (box j b i)

abbrev left (i : Fin (m+1)) :=
  (linearChart (standardForm k i) (pullback.fst p q ≫ j)).val

abbrev right (i : Fin (n+1)) :=
  (linearChart (standardForm k i) (pullback.snd p q ≫ b)).val

abbrev ratioL (i u : Fin (m+1)) :=
  localRatio (standardForm k i) (standardForm k u) (pullback.fst p q ≫ j)
abbrev ratioR (i u : Fin (n+1)) :=
  localRatio (standardForm k i) (standardForm k u) (pullback.snd p q ≫ b)

theorem left_le (i : I) : patchAt p q j b i ≤ left p q j i.1 :=
  inf_le_left (a := left p q j i.1) (b := right p q b i.2)
theorem right_le (i : I) : patchAt p q j b i ≤ right p q b i.2 :=
  inf_le_right (a := left p q j i.1) (b := right p q b i.2)

def sectionAt (i u : I) : Γ(Z,patchAt p q j b i) :=
  (Z).presheaf.map (homOfLE (left_le p q j b i)).op (ratioL p q j i.1 u.1) *
  (Z).presheaf.map (homOfLE (right_le p q j b i)).op (ratioR p q b i.2 u.2)

theorem section_diag (i : I) : sectionAt p q j b i i = 1 := by
  simp only [sectionAt,ratioL,ratioR,localRatio_diag,map_one,mul_one]

theorem section_res (i u : I) {V : (Z).Opens} (h : V ≤ patchAt p q j b i) :
    (Z).presheaf.map (homOfLE h).op (sectionAt p q j b i u) =
      (Z).presheaf.map (homOfLE (h.trans (left_le p q j b i))).op (ratioL p q j i.1 u.1) *
      (Z).presheaf.map (homOfLE (h.trans (right_le p q j b i))).op (ratioR p q b i.2 u.2) := by
  simp only [sectionAt,map_mul,← CommRingCat.comp_apply,← CategoryTheory.Functor.map_comp]
  rfl

theorem section_cocycle (i u w : I) {V : (Z).Opens} (h : V ≤ patchAt p q j b i)
    (h' : V ≤ patchAt p q j b u) :
    (Z).presheaf.map (homOfLE h).op (sectionAt p q j b i u) *
    (Z).presheaf.map (homOfLE h').op (sectionAt p q j b u w) =
    (Z).presheaf.map (homOfLE h).op (sectionAt p q j b i w) := by
  rw [section_res,section_res,section_res,mul_mul_mul_comm]
  exact congrArg₂ (· * ·)
    (localRatio_cocycle _ _ _ _ (h.trans (left_le p q j b i)) (h'.trans (left_le p q j b u)))
    (localRatio_cocycle _ _ _ _ (h.trans (right_le p q j b i)) (h'.trans (right_le p q j b u)))

theorem section_open (i u : I) :
    (Z).basicOpen (sectionAt p q j b i u) =
      patchAt p q j b i ⊓ patchAt p q j b u := by
  rw [sectionAt,Scheme.basicOpen_mul,Scheme.basicOpen_res,Scheme.basicOpen_res,
    ratioL,ratioR,localRatio_open,localRatio_open]
  change ((left p q j i.1 ⊓ right p q b i.2) ⊓ (left p q j i.1 ⊓ left p q j u.1)) ⊓
      ((left p q j i.1 ⊓ right p q b i.2) ⊓ (right p q b i.2 ⊓ right p q b u.2)) =
    (left p q j i.1 ⊓ right p q b i.2) ⊓ (left p q j u.1 ⊓ right p q b u.2)
  exact le_antisymm
    (le_inf (inf_le_left.trans inf_le_left) (le_inf
      (inf_le_left.trans (inf_le_right.trans inf_le_right))
      (inf_le_right.trans (inf_le_right.trans inf_le_right))))
    (le_inf (le_inf inf_le_left (le_inf
      (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)))
      (le_inf inf_le_left (le_inf
        (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))))

end
end ConjectureE.ComparisonTheory.Enlarge
