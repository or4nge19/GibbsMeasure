/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.MirrorTranslation
public import GibbsMeasure.Specification.ReflectionPositivity.TranslationChessboard

/-!
# The chessboard estimate at a chamber mirror with a translation

The even Grassmann insertions depending on the photon configuration form a commutative ring
`ConfigEven` (pointwise, the even part of the exterior algebra being commutative). The translation
of the chamber sites and of the configurations by a lattice vector `a` (`shiftAut a`) and the
Grassmann reflection of a split mirror together with the reflection of the configurations
(`reflectAut`) are multiplicative automorphisms of it, with

* `shiftAut a * shiftAut b = shiftAut (a + b)`, `shiftAut 0 = 1` (`shiftAut_mul`, `shiftAut_zero`);
* `reflectAut * reflectAut = 1` (`reflectAut_mul_self`);
* `reflectAut * shiftAut (p v) * reflectAut = shiftAut (p (R v))`, `R` the linear part of the
  mirror (`reflectAut_mul_shiftAut_mul_reflectAut`); for `v` along the normal, `R v = -v`.

The chamber functional is covariant under the translation:
`Z_τ[shiftAut a G] = Z_{τ_a* τ}[G]` (`chamberFunctional_shiftAut`), from
`AbelianGauge.chamberFunctional_pullbackConfig`.

These are the hypotheses on `T` and `Θ` of the one-direction chessboard estimate
`MeasureTheory.GibbsMeasure.norm_pow_prod_le_prod_slabFold` ([LP1] `thm:slab-chessboard`).

## Main definitions

* `AffineSignedPerm.ConfigEven`: the even Grassmann insertions.
* `AffineSignedPerm.shiftAut`, `AffineSignedPerm.ChamberSplit.reflectAut`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.1, Proposition `thm:slab-chessboard`.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s]

omit [DecidableEq X] [Fintype X] in
/-- The linear part of a translation is the identity. -/
theorem signedPerm_translate {p : (Fin (n + 1) → ℤ) →+ X} (a : X) :
    (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).signedPerm = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · funext j
    rfl
  · rfl

/-- **The translation substitution is the relabeling by the translation of the chamber sites.** -/
theorem isometrySubst_translate [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
    {p : (Fin (n + 1) → ℤ) →+ X} (a : X) :
    AbelianGauge.isometrySubst (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a)
      (1 : Matrix s s ℂ) 1 = siteRelabel (siteShift a) := by
  have hR := signedPerm_translate (p := p) a
  refine LinearMap.ext fun v ↦ ?_
  ext q
  obtain ⟨⟨⟨y, α⟩, c⟩, rfl⟩ := toLex.surjective q
  have hE : (chamberEquiv (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).toEquiv
      (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).signedPerm).symm y =
      (siteShift a).symm y := by
    rw [hR]
    refine Prod.ext ?_ ?_
    · change (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).toEquiv.symm y.1 = y.1 + -a
      rw [Equiv.symm_apply_eq, LatticeIsometry.translate_apply, neg_add_cancel_right]
    · simp [chamberEquiv, siteShift]
  fin_cases c <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, AbelianGauge.isometrySubst,
      LinearMap.comp_apply, LinearEquiv.coe_coe, relabel_apply, siteRelabel_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm,
      Equiv.refl_apply, pairMap_apply_toLex_zero, pairMap_apply_toLex_one, transpose_apply,
      kroneckerMap_apply, one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, hE]
    rw [← Fintype.sum_prod_type']
    simp

/-! ### The even Grassmann insertions and their automorphisms -/

variable (p : (Fin (n + 1) → ℤ) →+ X) (r : ℝ) (s) in
/-- **The even Grassmann insertions** depending on the photon configuration: a commutative ring,
the even part of the exterior algebra being commutative. -/
abbrev ConfigEven :=
  AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
    CliffordAlgebra.even (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))

variable {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

/-- The translation of an insertion by `a`, as a function. -/
def shiftFun (a : X) (G : ConfigEven s p r) : ConfigEven s p r :=
  fun c ↦ ⟨map (siteRelabel (siteShift a)) (G (AbelianGauge.pullbackConfig
    (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) r 1 c)), map_mem_even _ (G _).2⟩

omit [AddCommGroup X] [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s] in
theorem map_siteRelabel_map_siteRelabel (P Q : X × SignedPerm (Fin (n + 1)) ≃
    X × SignedPerm (Fin (n + 1)))
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    map (siteRelabel P) (map (siteRelabel Q) x) = map (siteRelabel (Q.trans P)) x := by
  rw [← AlgHom.comp_apply, map_comp_map, siteRelabel_comp]

omit [DecidableEq X] [DecidableEq s] [Fintype s] in
theorem shiftFun_shiftFun (a b : X) (G : ConfigEven s p r) :
    shiftFun a (shiftFun b G) = shiftFun (a + b) G := by
  funext c
  refine Subtype.ext ?_
  simp only [shiftFun, map_siteRelabel_map_siteRelabel, siteShift_trans,
    AbelianGauge.pullbackConfig_translate_translate, add_comm b a]

omit [DecidableEq X] [DecidableEq s] [Fintype s] in
theorem shiftFun_zero (G : ConfigEven s p r) : shiftFun 0 G = G := by
  funext c
  refine Subtype.ext ?_
  simp only [shiftFun, siteShift_zero, siteRelabel_refl, ExteriorAlgebra.map_id,
    AlgHom.id_apply, AbelianGauge.pullbackConfig_translate_zero]

/-- **The translation of the insertions** by `a`, a multiplicative automorphism. -/
def shiftAut (a : X) : MulAut (ConfigEven s p r) where
  toFun := shiftFun a
  invFun := shiftFun (-a)
  left_inv G := by rw [shiftFun_shiftFun, neg_add_cancel, shiftFun_zero]
  right_inv G := by rw [shiftFun_shiftFun, add_neg_cancel, shiftFun_zero]
  map_mul' G H := by
    funext c
    exact Subtype.ext (map_mul _ _ _)

omit [DecidableEq X] [DecidableEq s] [Fintype s] in
theorem shiftAut_apply (a : X) (G : ConfigEven s p r) : shiftAut a G = shiftFun a G :=
  rfl

omit [DecidableEq X] [DecidableEq s] [Fintype s] in
theorem shiftAut_mul (a b : X) :
    shiftAut (p := p) (r := r) (s := s) a * shiftAut b = shiftAut (a + b) :=
  MulEquiv.ext fun G ↦ shiftFun_shiftFun a b G

omit [DecidableEq X] [DecidableEq s] [Fintype s] in
theorem shiftAut_zero : shiftAut (p := p) (r := r) (s := s) (0 : X) = 1 :=
  MulEquiv.ext fun G ↦ shiftFun_zero G

omit [DecidableEq X] [DecidableEq s] [Fintype s] in
theorem shiftAut_pow (a : X) (k : ℕ) :
    shiftAut (p := p) (r := r) (s := s) a ^ k = shiftAut (k • a) := by
  induction k with
  | zero => rw [pow_zero, zero_smul, shiftAut_zero]
  | succ k ih => rw [pow_succ, ih, shiftAut_mul, succ_nsmul]

namespace ChamberSplit

variable (S : ChamberSplit p) {γ : Fin (n + 1) → Matrix s s ℂ}

/-- The Grassmann reflection keeps the even elements. -/
theorem reflect_mem_even (γ : Fin (n + 1) → Matrix s s ℂ)
    {x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    S.reflect γ x ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) := by
  have h := mapSemilinear_mem_even (grassmannReflection (chamberReflect S.refl)
    (S.spinRefl γ)) hx
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at h ⊢
  exact (CliffordAlgebra.reverse_mem_evenOdd_iff _).2 h

/-- The Grassmann reflection is multiplicative on the even elements. -/
theorem reflect_mul_of_mem_even (γ : Fin (n + 1) → Matrix s s ℂ)
    {x y : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hy : y ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    S.reflect γ (x * y) = S.reflect γ x * S.reflect γ y := by
  rw [reflect, map_mul, CliffordAlgebra.reverse.map_mul]
  exact ((Subalgebra.mem_center_iff.1 (even_le_center (S.reflect_mem_even γ hy)))
    (S.reflect γ x)).symm

/-- The reflection of an insertion, as a function. -/
def reflectFun (γ : Fin (n + 1) → Matrix s s ℂ) (G : ConfigEven s p r) : ConfigEven s p r :=
  fun c ↦ ⟨S.reflect γ (G (AbelianGauge.reflect S.refl r 1 c)), S.reflect_mem_even γ (G _).2⟩

theorem reflectFun_reflectFun (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (G : ConfigEven s p r) :
    S.reflectFun γ (S.reflectFun γ G) = G := by
  funext c
  refine Subtype.ext ?_
  simp only [reflectFun, AbelianGauge.reflect_reflect, S.reflect_reflect hγ hγγ]

/-- **The reflection of the insertions**, a multiplicative involution. -/
def reflectAut (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) :
    MulAut (ConfigEven s p r) where
  toFun := S.reflectFun γ
  invFun := S.reflectFun γ
  left_inv := S.reflectFun_reflectFun hγ hγγ
  right_inv := S.reflectFun_reflectFun hγ hγγ
  map_mul' G H := by
    funext c
    exact Subtype.ext (S.reflect_mul_of_mem_even γ (H _).2)

variable (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

theorem reflectAut_apply (G : ConfigEven s p r) :
    S.reflectAut hγ hγγ G = S.reflectFun γ G :=
  rfl

theorem reflectAut_mul_self : S.reflectAut (r := r) hγ hγγ * S.reflectAut hγ hγγ = 1 :=
  MulEquiv.ext fun G ↦ S.reflectFun_reflectFun hγ hγγ G

/-- **The reflection conjugates a translation along the normal to the reflected translation**:
`Θ T_{p v} Θ = T_{p (R v)}`. -/
theorem reflectAut_mul_shiftAut_mul_reflectAut (v : Fin (n + 1) → ℤ) :
    S.reflectAut (r := r) hγ hγγ * shiftAut (p v) * S.reflectAut hγ hγγ =
      shiftAut (p (S.refl.signedPerm • v)) := by
  refine MulEquiv.ext fun G ↦ ?_
  funext c
  refine Subtype.ext ?_
  have hP : (S.chamberReflectPerm.trans (siteShift (p v))).trans S.chamberReflectPerm =
      siteShift (p (S.refl.signedPerm • v)) :=
    Equiv.ext fun x ↦ chamberReflect_siteShift_chamberReflect S.refl v x
  simp only [MulAut.mul_apply, reflectAut_apply, shiftAut_apply, reflectFun, shiftFun]
  rw [S.reflect_map_siteRelabel_reflect hγ hγγ, hP,
    AbelianGauge.reflect_pullbackConfig_translate_reflect]

end ChamberSplit

variable [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- **Translation covariance of the chamber functional**: `Z_τ[T_a G] = Z_{τ_a* τ}[G]`. -/
theorem chamberFunctional_shiftAut (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (hr : 0 < r) (a : X)
    (G : ConfigEven s p r) :
    AbelianGauge.chamberFunctional p γ w ρ M τ r (fun c ↦ (shiftAut a G c : _)) =
      AbelianGauge.chamberFunctional p γ w ρ M (pullbackLinkField
        (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) τ) r (fun c ↦ (G c : _)) := by
  rw [AbelianGauge.chamberFunctional_pullbackConfig _ w ρ M τ hr (S := 1) (S' := 1) (mul_one 1)
    (fun v ↦ by rw [Matrix.one_mul, Matrix.mul_one, signedPerm_translate, one_smul]),
    isometrySubst_translate]
  rfl

end AffineSignedPerm
