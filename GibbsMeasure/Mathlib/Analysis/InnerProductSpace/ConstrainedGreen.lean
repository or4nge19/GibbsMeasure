/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The Green operator of a form positive on a subspace

Let `E` be a finite-dimensional real inner product space, `K` a subspace and `Δ : E → E` a linear
operator whose form is positive on `K`: `⟪h, Δ h⟫ > 0` for `0 ≠ h ∈ K` (`Submodule.IsPosOn`). The
**compression** `P_K Δ|_K : K → K` (`Submodule.compression`, `P_K` the orthogonal projection) is
then injective, hence invertible, and the **constrained Green operator**
`𝔊 = (P_K Δ|_K)⁻¹ P_K : E → K` (`Submodule.constrainedGreen`) is the unique solution operator of

  `⟪x, Δ (𝔊 f)⟫ = ⟪x, f⟫` for all `x ∈ K`

(`Submodule.inner_apply_constrainedGreen`, `Submodule.constrainedGreen_eq`). On `K` it inverts
`Δ`: `𝔊 (Δ h) = h` (`Submodule.constrainedGreen_apply_self`). For a symmetric `W` the operator
`T = 𝔊 W` on `K` is symmetric for the form of `Δ`:
`⟪g, Δ (𝔊 (W h))⟫ = ⟪g, W h⟫ = ⟪W g, h⟫` (`Submodule.inner_apply_constrainedGreen_symm`), and the
perturbed Hessian is `⟪h, (Δ + W) h⟫ = ⟪h, Δ h⟫ + ⟪h, Δ (T h)⟫` (`Submodule.inner_add_apply_eq`).

**The energy space** (`Submodule.EnergySpace`): for symmetric `Δ` positive on `K`, `K` with the
inner product `⟪x, Δ y⟫` is an inner product space, on which `T = 𝔊 W`
(`Submodule.energyGreenComp`) is symmetric (`Submodule.isSymmetric_energyGreenComp`) and
`⟪h + T h, h⟫_Δ = ⟪h, (Δ + W) h⟫` (`Submodule.inner_add_energyGreenComp_self`): the hypotheses
`hT`, `hf''` of `Convex.add_le_of_hessian_eq_inner_add` (RS14 Lemma 4.1).

This is the linear algebra of the constrained Green operator `𝔊 = (Δ₁|_K)⁻¹` of T. Bałaban,
CMP 102 (1985), 277, Sect. E, and CMP 99 (1985), 389, (3.153) (`𝔊 = G₁ 𝔓* = 𝔓 G₁`), on the
tangent space `K = ker Q ∩ ker (R D*)` of the constrained gauge slice, as used by research note
RS14, Lemma 4.1, (4.1) and (4.7): the inverse identity holds by construction, and positivity of
`Δ₁` on `K` is the input (`Submodule.IsPosOn`), which for the physical operator is the
coercivity of the gauge-fixed form on `K`.

## Searches

Mathlib `d13f23b7`: `LinearMap.IsSymmetric`, `Submodule.orthogonalProjectionOnto`,
`LinearEquiv.ofInjectiveEndo`; no Green operator of a form restricted to a subspace (searched
`compression`, `Galerkin`, `LaxMilgram` — Lax–Milgram is `IsCoercive.continuousLinearEquivOfBilin`
on a whole Hilbert space, not on a subspace with the ambient inner product on the right side).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (K : Submodule ℝ E) (Δ : E →ₗ[ℝ] E)

/-- **The form of `Δ` is positive on `K`**: `⟪h, Δ h⟫ > 0` for `0 ≠ h ∈ K`. -/
def IsPosOn : Prop :=
  ∀ h ∈ K, h ≠ 0 → 0 < ⟪h, Δ h⟫_ℝ

/-- **The compression** `P_K Δ|_K : K → K` of `Δ` to `K`. -/
noncomputable def compression : K →ₗ[ℝ] K :=
  K.orthogonalProjectionOnto.toLinearMap ∘ₗ Δ ∘ₗ K.subtype

theorem inner_compression (x h : K) : ⟪x, K.compression Δ h⟫_ℝ = ⟪(x : E), Δ h⟫_ℝ :=
  inner_orthogonalProjectionOnto_eq_of_mem_left x (Δ h)

variable {K Δ}

theorem injective_compression (hpos : K.IsPosOn Δ) : Function.Injective (K.compression Δ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h hh
  by_contra h0
  have h0' : (h : E) ≠ 0 := fun h' ↦ h0 (Subtype.ext h')
  have h1 := hpos h h.2 h0'
  have h2 := K.inner_compression Δ h h
  rw [hh, inner_zero_right] at h2
  linarith

variable (K Δ) in
/-- **The constrained Green operator** `𝔊 = (P_K Δ|_K)⁻¹ P_K : E → K` of a form positive on `K`. -/
noncomputable def constrainedGreen (hpos : K.IsPosOn Δ) : E →ₗ[ℝ] K :=
  (LinearEquiv.ofInjectiveEndo _ (injective_compression hpos)).symm.toLinearMap ∘ₗ
    K.orthogonalProjectionOnto.toLinearMap

theorem compression_constrainedGreen (hpos : K.IsPosOn Δ) (f : E) :
    K.compression Δ (K.constrainedGreen Δ hpos f) = K.orthogonalProjectionOnto f :=
  (LinearEquiv.ofInjectiveEndo _ (injective_compression hpos)).apply_symm_apply _

/-- **The inverse identity** (RS14 (4.7), CMP 99 (3.153)): `⟪x, Δ (𝔊 f)⟫ = ⟪x, f⟫` for `x ∈ K`. -/
theorem inner_apply_constrainedGreen (hpos : K.IsPosOn Δ) {x : E} (hx : x ∈ K) (f : E) :
    ⟪x, Δ (K.constrainedGreen Δ hpos f)⟫_ℝ = ⟪x, f⟫_ℝ := by
  have h := congrArg (fun y : K ↦ ⟪(⟨x, hx⟩ : K), y⟫_ℝ) (compression_constrainedGreen hpos f)
  simp only [inner_compression, inner_orthogonalProjectionOnto_eq_of_mem_left] at h
  exact h

/-- **Uniqueness**: a solution `g ∈ K` of `⟪x, Δ g⟫ = ⟪x, f⟫` for all `x ∈ K` is `𝔊 f`. -/
theorem constrainedGreen_eq (hpos : K.IsPosOn Δ) {g : E} (hg : g ∈ K) {f : E}
    (h : ∀ x ∈ K, ⟪x, Δ g⟫_ℝ = ⟪x, f⟫_ℝ) : (K.constrainedGreen Δ hpos f : E) = g := by
  set d : E := (K.constrainedGreen Δ hpos f : E) - g with hd
  have hdK : d ∈ K := K.sub_mem (K.constrainedGreen Δ hpos f).2 hg
  have h0 : ⟪d, Δ d⟫_ℝ = 0 := by
    rw [hd, map_sub, inner_sub_right, inner_apply_constrainedGreen hpos hdK, h d hdK, sub_self]
  by_contra hne
  have := hpos d hdK (sub_ne_zero.2 hne)
  linarith

/-- **`𝔊` inverts `Δ` on `K`**: `𝔊 (Δ h) = h` for `h ∈ K`. -/
theorem constrainedGreen_apply_self (hpos : K.IsPosOn Δ) {h : E} (hh : h ∈ K) :
    (K.constrainedGreen Δ hpos (Δ h) : E) = h :=
  constrainedGreen_eq hpos hh fun _ _ ↦ rfl

/-- **`𝔊 W` is symmetric for the form of `Δ`** if `W` is symmetric (RS14 (4.6)):
`⟪g, Δ (𝔊 (W h))⟫ = ⟪h, Δ (𝔊 (W g))⟫` for `g, h ∈ K`. -/
theorem inner_apply_constrainedGreen_symm (hpos : K.IsPosOn Δ) {W : E →ₗ[ℝ] E}
    (hW : W.IsSymmetric) {g h : E} (hg : g ∈ K) (hh : h ∈ K) :
    ⟪g, Δ (K.constrainedGreen Δ hpos (W h))⟫_ℝ = ⟪h, Δ (K.constrainedGreen Δ hpos (W g))⟫_ℝ := by
  rw [inner_apply_constrainedGreen hpos hg, inner_apply_constrainedGreen hpos hh, ← hW g h,
    real_inner_comm]

/-- **The perturbed Hessian is the form of `1 + 𝔊 W`** (RS14 (4.4)):
`⟪h, (Δ + W) h⟫ = ⟪h, Δ h⟫ + ⟪h, Δ (𝔊 (W h))⟫` for `h ∈ K`. -/
theorem inner_add_apply_eq (hpos : K.IsPosOn Δ) (W : E →ₗ[ℝ] E) {h : E} (hh : h ∈ K) :
    ⟪h, (Δ + W) h⟫_ℝ = ⟪h, Δ h⟫_ℝ + ⟪h, Δ (K.constrainedGreen Δ hpos (W h))⟫_ℝ := by
  rw [LinearMap.add_apply, inner_add_right, inner_apply_constrainedGreen hpos hh]

/-! ### The energy inner product on `K` -/

/-- **The subspace `K` with the energy inner product** `⟪x, y⟫_Δ = ⟪x, Δ y⟫`, the inner product of
RS14 Lemma 4.1 (`a(h, g) = ⟨h, Δ₁ g⟩`) in which `T = 𝔊 W` is symmetric (the operator `Δ` enters
through the instances only). -/
@[nolint unusedArguments]
def EnergySpace (K : Submodule ℝ E) (_Δ : E →ₗ[ℝ] E) : Type _ := K

instance : AddCommGroup (EnergySpace K Δ) := inferInstanceAs (AddCommGroup K)

instance : Module ℝ (EnergySpace K Δ) := inferInstanceAs (Module ℝ K)

variable (K Δ) in
/-- The identification of the energy space with `K`. -/
def EnergySpace.equiv : EnergySpace K Δ ≃ₗ[ℝ] K := LinearEquiv.refl ℝ K

variable [hΔ : Fact Δ.IsSymmetric] [hpos : Fact (K.IsPosOn Δ)]

noncomputable instance EnergySpace.core : InnerProductSpace.Core ℝ (EnergySpace K Δ) where
  inner x y := ⟪((EnergySpace.equiv K Δ x : K) : E), Δ (EnergySpace.equiv K Δ y)⟫_ℝ
  conj_inner_symm x y := by
    rw [conj_trivial, real_inner_comm, hΔ.out]
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    by_cases hx : ((EnergySpace.equiv K Δ x : K) : E) = 0
    · rw [hx, inner_zero_left]
    · exact (hpos.out _ (EnergySpace.equiv K Δ x).2 hx).le
  add_left x y z := by
    simp only [map_add, Submodule.coe_add, inner_add_left]
  smul_left x y r := by
    simp only [map_smul, Submodule.coe_smul, real_inner_smul_left, conj_trivial]
  definite x hx := by
    by_contra hne
    have hne' : ((EnergySpace.equiv K Δ x : K) : E) ≠ 0 := fun h ↦
      hne ((EnergySpace.equiv K Δ).injective (Subtype.ext (by rw [h]; rfl)))
    exact (hpos.out _ (EnergySpace.equiv K Δ x).2 hne').ne' hx

noncomputable instance : NormedAddCommGroup (EnergySpace K Δ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (EnergySpace K Δ) := .ofCore _

omit [FiniteDimensional ℝ E] in
theorem EnergySpace.inner_def (x y : EnergySpace K Δ) :
    ⟪x, y⟫_ℝ = ⟪((EnergySpace.equiv K Δ x : K) : E), Δ (EnergySpace.equiv K Δ y)⟫_ℝ :=
  rfl

variable (K Δ) in
/-- **The operator `T = 𝔊 W` on the energy space** (RS14 (4.3)–(4.6)). -/
noncomputable def energyGreenComp (W : E →ₗ[ℝ] E) : EnergySpace K Δ →ₗ[ℝ] EnergySpace K Δ :=
  (EnergySpace.equiv K Δ).symm.toLinearMap ∘ₗ K.constrainedGreen Δ hpos.out ∘ₗ W ∘ₗ
    K.subtype ∘ₗ (EnergySpace.equiv K Δ).toLinearMap

/-- **The form of `T = 𝔊 W`**: `⟪T x, y⟫_Δ = ⟪y, W x⟫` (RS14 (4.6)). -/
theorem inner_energyGreenComp (W : E →ₗ[ℝ] E) (x y : EnergySpace K Δ) :
    ⟪energyGreenComp K Δ W x, y⟫_ℝ =
      ⟪((EnergySpace.equiv K Δ y : K) : E), W (EnergySpace.equiv K Δ x)⟫_ℝ := by
  rw [EnergySpace.inner_def]
  change ⟪(K.constrainedGreen Δ hpos.out (W (EnergySpace.equiv K Δ x)) : E),
      Δ (EnergySpace.equiv K Δ y)⟫_ℝ = _
  rw [← hΔ.out, real_inner_comm,
    inner_apply_constrainedGreen hpos.out (EnergySpace.equiv K Δ y).2]

/-- **`T = 𝔊 W` is symmetric for the energy inner product** if `W` is symmetric (RS14 (4.6)). -/
theorem isSymmetric_energyGreenComp {W : E →ₗ[ℝ] E} (hW : W.IsSymmetric) :
    (energyGreenComp K Δ W).IsSymmetric := by
  intro x y
  rw [inner_energyGreenComp, show ⟪x, energyGreenComp K Δ W y⟫_ℝ =
    ⟪energyGreenComp K Δ W y, x⟫_ℝ from real_inner_comm _ _, inner_energyGreenComp]
  exact ((hW _ _).symm).trans (real_inner_comm _ _)

/-- **The perturbed Hessian in the energy inner product** (RS14 (4.4)): for `h ∈ K`,
`⟪h + T h, h⟫_Δ = ⟪h, (Δ + W) h⟫`; this is the hypothesis `hf''` of
`Convex.add_le_of_hessian_eq_inner_add` on the energy space. -/
theorem inner_add_energyGreenComp_self (W : E →ₗ[ℝ] E) (h : EnergySpace K Δ) :
    ⟪h + energyGreenComp K Δ W h, h⟫_ℝ =
      ⟪((EnergySpace.equiv K Δ h : K) : E), (Δ + W) (EnergySpace.equiv K Δ h)⟫_ℝ := by
  rw [inner_add_left, inner_energyGreenComp, EnergySpace.inner_def, LinearMap.add_apply,
    inner_add_right]

end Submodule
