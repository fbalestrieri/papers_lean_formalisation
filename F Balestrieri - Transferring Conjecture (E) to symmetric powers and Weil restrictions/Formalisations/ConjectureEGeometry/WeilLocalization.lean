import ConjectureEGeometry.WeilAffine

/-! # Weil restriction on a principal affine chart

The image of the principal open D(a) in an affine Weil restriction is
the principal open of the determinant of multiplication by the universal
value of a. This comparison uses all test algebras, including nonreduced ones.
-/
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace ConjectureEGeometry.WeilAffine
noncomputable section
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {ι : Type u} [Fintype ι] (b : Module.Basis ι k K)
  {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
  {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

def universalValue (A : Type u) [CommRing A] [Algebra K A] := affinePoints b A (AlgHom.id _ _)

def restrictionMap (f : A →ₐ[K] B) : affineRing b A →ₐ[k] affineRing b B :=
  (affinePoints b A).symm ((universalValue b B).comp f)

@[simp] theorem points_restrictionMap (f : A →ₐ[K] B) (h : affineRing b B →ₐ[k] R) :
    affinePoints b A (h.comp (restrictionMap b f)) = (affinePoints b B h).comp f := by
  rw [affinePoints_natural, restrictionMap, Equiv.apply_symm_apply]
  have evalB : (changeAlgebra h).comp (universalValue b B) = affinePoints b B h := by
    simpa [universalValue] using (affinePoints_natural b B (AlgHom.id _ _) h).symm
  exact AlgHom.ext fun x => DFunLike.congr_fun evalB (f x)

@[simp] theorem restrictionMap_id : restrictionMap b (AlgHom.id K A) = AlgHom.id k _ := by
  apply (affinePoints b A).injective
  simp [restrictionMap, universalValue]

@[simp] theorem restrictionMap_comp (f : A →ₐ[K] B) (g : B →ₐ[K] C) :
    restrictionMap b (g.comp f) = (restrictionMap b g).comp (restrictionMap b f) := by
  apply (affinePoints b A).injective
  rw [points_restrictionMap]
  simp [restrictionMap, AlgHom.comp_assoc]

variable [DecidableEq ι]

def mulMatrix (x : K ⊗[k] R) : Matrix ι ι R :=
  fun i j => coeff b (x * (b j ⊗ₜ[k] (1:R))) i

def normValue (x : K ⊗[k] R) : R := (mulMatrix b x).det

theorem normValue_isUnit (x : K ⊗[k] R) : IsUnit (normValue b x) ↔ IsUnit x := by
  let c := Algebra.TensorProduct.comm k K R
  let basis := b.baseChange R
  have eq : mulMatrix b x = Algebra.leftMulMatrix basis (c x) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    simp [mulMatrix, coeff, c, basis, map_mul]
  change IsUnit (mulMatrix b x).det ↔ _
  rw [eq, ← Matrix.isUnit_iff_isUnit_det, Algebra.leftMulMatrix_apply,
    LinearMap.isUnit_toMatrix_iff, Algebra.lmul_isUnit_iff]
  exact isUnit_map_iff c x

theorem normValue_changeAlgebra (f : R →ₐ[k] S) (x : K ⊗[k] R) :
    f (normValue b x) = normValue b (changeAlgebra f x) := by
  rw [normValue, AlgHom.map_det, normValue]
  apply congrArg Matrix.det
  ext i j
  change f (coeff b (x * (b j ⊗ₜ[k] (1:R))) i) = _
  rw [← coeff_changeAlgebra, map_mul, changeAlgebra_tmul, map_one]
  rfl

def chartNorm (a : A) := normValue b (universalValue b A a)

theorem chartNorm_test (a : A) (f : affineRing b A →ₐ[k] R) :
    IsUnit (f (chartNorm b a)) ↔ IsUnit (affinePoints b A f a) := by
  rw [chartNorm, normValue_changeAlgebra, normValue_isUnit]
  have h := DFunLike.congr_fun (affinePoints_natural b A (AlgHom.id _ _) f) a
  simpa [universalValue] using (congrArg IsUnit h.symm).to_iff

section Away
variable {D H J T : Type u} [CommRing D] [CommRing H] [CommRing J] [CommRing T]
  [Algebra D H] [Algebra D J] [Algebra H J] [IsScalarTower D H J] [Algebra D T]
variable (a : H) [IsLocalization.Away a J]

private def liftAway (g : H →ₐ[D] T) (hu : IsUnit (g a)) : J →ₐ[D] T :=
  IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := g) (fun u => by
    obtain ⟨n,hn⟩ := u.property
    rw [← hn, map_pow]
    exact hu.pow n)

private theorem liftAway_comp (g : H →ₐ[D] T) (hu : IsUnit (g a)) :
    (liftAway (J := J) a g hu).comp (Algebra.algHom D H J) = g := by
  ext x
  apply IsLocalization.lift_eq

end Away

variable (f : A →ₐ[K] B) (a : A)
variable (loc : letI := f.toRingHom.toAlgebra; IsLocalization.Away a B)

include loc in
theorem restrictionMap_localization :
    letI := (restrictionMap b f).toRingHom.toAlgebra
    IsLocalization.Away (chartNorm b a) (affineRing b B) := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsLocalization.Away a B := loc
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let W := affineRing b A
  let Z := affineRing b B
  let j := restrictionMap b f
  letI : Algebra W Z := j.toRingHom.toAlgebra
  letI : IsScalarTower k W Z := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  let d := chartNorm b a
  let T := Localization.Away d
  let c := Algebra.algHom k W T
  have hd : IsUnit (j d) := by
    apply (chartNorm_test b a j).mpr
    change IsUnit ((affinePoints b A (restrictionMap b f)) a)
    rw [restrictionMap, Equiv.apply_symm_apply]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B) a).map (universalValue b B).toRingHom
  let go : T →ₐ[k] Z := liftAway d j hd
  have hgo : go.comp c = j := liftAway_comp d j hd
  have hu : IsUnit (affinePoints b A c a) :=
    (chartNorm_test b a c).mp (IsLocalization.Away.algebraMap_isUnit (S := T) d)
  let t : B →ₐ[K] K ⊗[k] T := liftAway a (affinePoints b A c) hu
  let back : Z →ₐ[k] T := (affinePoints b B).symm t
  have liftcomp : t.comp f = affinePoints b A c := liftAway_comp a _ hu
  have hb : back.comp j = c := by
    apply (affinePoints b A).injective
    rw [points_restrictionMap, show affinePoints b B back = t from (affinePoints b B).apply_symm_apply _]
    exact liftcomp
  have hbgo : back.comp go = AlgHom.id k T := by
    apply IsLocalization.algHom_ext (Submonoid.powers d)
    change (back.comp go).comp c = (AlgHom.id _ _).comp c
    rw [AlgHom.comp_assoc, hgo, hb, AlgHom.id_comp]
  have hback : go.comp back = AlgHom.id k Z := by
    apply (affinePoints b B).injective
    apply IsLocalization.algHom_ext (Submonoid.powers a)
    change (affinePoints b B (go.comp back)).comp f = (affinePoints b B (AlgHom.id k Z)).comp f
    rw [← points_restrictionMap, ← points_restrictionMap, AlgHom.comp_assoc, hb, hgo, AlgHom.id_comp]
  let iso := AlgEquiv.ofAlgHom go back hback hbgo
  let wiso : T ≃ₐ[W] Z := { iso.toRingEquiv with commutes' := fun x => DFunLike.congr_fun hgo x }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers d) wiso

include loc in
theorem restrictionMap_open :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (restrictionMap b f).toRingHom)) := by
  letI := (restrictionMap b f).toRingHom.toAlgebra
  letI := restrictionMap_localization b f a loc
  exact IsOpenImmersion.of_isLocalization (S := affineRing b B) (chartNorm b a)

end
end ConjectureEGeometry.WeilAffine
