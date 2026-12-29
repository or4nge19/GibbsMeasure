/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalCover
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.FunctionalGradient
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.ConstrainedGreenProjection

/-!
# The constrained Euler–Lagrange equations (99)–(111) of CMP 102

T. Bałaban, CMP 102 (1985), 277, (82)–(84), (99)–(111), pp. 290–294: on an open ball (77) with
fixed linear data (75)–(76), criticality is the vanishing of the derivative on the tangent space.

* `isCriticalConfiguration_id_re_iff_forall_apply_eq_zero`: for the real part of a holomorphic
  functional on the fibre of a complex-linear constraint;
* `Multiscale.exists_isCriticalConfiguration_re_iff_covariantGrad`: (99)–(100) for the functional
  (81) of Proposition 4 at the lift of `H_π`, on the balls (77) of the norm (43);
* `isCriticalConfiguration_id_iff_sub_add_constrainedGreen_add_eq_zero`: (101)–(111) from the
  properties of `H₁ B` and of `T₁` on the tangent space;
* `isCriticalConfiguration_id_iff_constrainedGreen_add_eq_zero_of_isSymmetric`: the same with
  `H₁ B` constructed and unique;
* `exists_mul_add_le_and_le_div_four_and_iff`: the radii (113)–(114).
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace LatticeGauge

/-- **Criticality on a neighbourhood with a linear constraint** (CMP 102 (82)–(83), abstract):
for `f` with the derivative `φ` at `x₀`, a continuous linear constraint `T` and a neighbourhood
`R` of `x₀`, `x₀` is critical in `R` on its fibre iff `φ` vanishes on `ker T`. -/
theorem isCriticalConfiguration_id_iff_forall_apply_eq_zero {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → ℝ} {φ : X →L[ℝ] ℝ}
    {x₀ : X} (hf : HasFDerivAt f φ x₀) (T : X →L[ℝ] Y) {R : Set X} (hR : R ∈ 𝓝 x₀) :
    IsCriticalConfiguration id f T R (T x₀) x₀ ↔ ∀ δ, T δ = 0 → φ δ = 0 := by
  refine ⟨fun h ↦ h.apply_eq_zero_of_chart (Ψ := id) rfl T ?_ (fun δ _ ↦ ?_) hf, fun h ↦ ?_⟩
  · filter_upwards [hR] with x hx hTx using ⟨hx, hTx⟩
  · fun_prop
  · exact isCriticalConfiguration_of_apply_eq_zero (j := id) (κ := id) (G := T)
      (mem_of_mem_nhds hR) rfl differentiableAt_id T.hasFDerivAt hf hR (fun _ _ ↦ rfl)
      (fun _ _ _ hW ↦ hW) h

/-- **Criticality of the real part of a holomorphic functional on the fibre of a complex-linear
constraint**: for `F` with the complex derivative `ℓ` at `x₀`, `x₀` is critical for `Re F` in a
neighbourhood `R` on its fibre iff `ℓ` vanishes on `ker T` (the kernel is stable under `i`). -/
theorem isCriticalConfiguration_id_re_iff_forall_apply_eq_zero {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {F : X → ℂ} {ℓ : X →L[ℂ] ℂ} {x₀ : X} (hF : HasFDerivAt F ℓ x₀) (T : X →L[ℂ] Y) {R : Set X}
    (hR : R ∈ 𝓝 x₀) :
    IsCriticalConfiguration id (fun x ↦ (F x).re) T R (T x₀) x₀ ↔ ∀ δ, T δ = 0 → ℓ δ = 0 := by
  have hre : HasFDerivAt (fun x ↦ (F x).re) (Complex.reCLM.comp (ℓ.restrictScalars ℝ)) x₀ :=
    Complex.reCLM.hasFDerivAt.comp x₀ (hF.restrictScalars ℝ)
  refine (isCriticalConfiguration_id_iff_forall_apply_eq_zero hre (T.restrictScalars ℝ) hR).trans
    ⟨fun h δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · have h1 : (ℓ δ).re = 0 := h δ hδ
    have h2 : (ℓ (Complex.I • δ)).re = 0 := h (Complex.I • δ) (by
      change T (Complex.I • δ) = 0
      rw [map_smul, hδ, smul_zero])
    rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at h2
    refine Complex.ext (by rw [Complex.zero_re]; exact h1) ?_
    rw [Complex.zero_im]
    linarith
  · change (ℓ δ).re = 0
    rw [h δ hδ, Complex.zero_re]

/-- **Criticality of the real part on a real-linear fibre**: for `F` with the complex derivative
`ℓ` at `x₀` and a real-linear constraint `M` (e.g. a complex constraint together with the condition
that a field be Hermitian), `x₀` is critical for `Re F` on its fibre iff `Re (ℓ δ) = 0` on
`ker M`. -/
theorem isCriticalConfiguration_id_re_iff_forall_re_apply_eq_zero {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → ℂ} {ℓ : X →L[ℂ] ℂ} {x₀ : X} (hF : HasFDerivAt F ℓ x₀) (M : X →L[ℝ] Y) {R : Set X}
    (hR : R ∈ 𝓝 x₀) :
    IsCriticalConfiguration id (fun x ↦ (F x).re) M R (M x₀) x₀ ↔
      ∀ δ, M δ = 0 → (ℓ δ).re = 0 := by
  have hre : HasFDerivAt (fun x ↦ (F x).re) (Complex.reCLM.comp (ℓ.restrictScalars ℝ)) x₀ :=
    Complex.reCLM.hasFDerivAt.comp x₀ (hF.restrictScalars ℝ)
  exact (isCriticalConfiguration_id_iff_forall_apply_eq_zero hre M hR).trans
    (forall_congr' fun δ ↦ imp_congr_right fun _ ↦ Iff.rfl)

/-- **CMP 102 (84)**, abstract: the derivative of `c + J B + ½ (P B B - J′ (Q B B)) + V B` at `B` is
`δ ↦ J δ + ½ (P B δ + P δ B - J′ (Q B δ + Q δ B)) + V′ δ` (the polarisation of the quadratic
form `⟨B, Δ₁ B⟩ = P B B - J′ (Q B B)` of (79)). -/
theorem hasFDerivAt_add_half_sub_add {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (c : ℂ) (J : E →L[ℂ] ℂ) (P : E →L[ℂ] E →L[ℂ] ℂ)
    (J' : Y →L[ℂ] ℂ) (Q : E →L[ℂ] E →L[ℂ] Y) {V : E → ℂ} {V' : E →L[ℂ] ℂ} {B : E}
    (hV : HasFDerivAt V V' B) :
    HasFDerivAt (fun B ↦ c + J B + (1 / 2 : ℂ) * (P B B - J' (Q B B)) + V B)
      (J + (1 / 2 : ℂ) • (P B + P.flip B - J'.comp (Q B + Q.flip B)) + V') B := by
  have h2 : HasFDerivAt (fun B : E ↦ P B B)
      ((P B).comp (ContinuousLinearMap.id ℂ E) + P.flip B) B :=
    P.hasFDerivAt.clm_apply (hasFDerivAt_id B)
  have h3 : HasFDerivAt (fun B : E ↦ J' (Q B B))
      (J'.comp ((Q B).comp (ContinuousLinearMap.id ℂ E) + Q.flip B)) B :=
    J'.hasFDerivAt.comp B (Q.hasFDerivAt.clm_apply (hasFDerivAt_id B))
  refine ((((hasFDerivAt_const c B).add J.hasFDerivAt).add
    ((h2.sub h3).const_mul (1 / 2 : ℂ))).add hV).congr_fderiv
    (ContinuousLinearMap.ext fun δ ↦ ?_)
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, map_add, smul_eq_mul, zero_add]

/-- **CMP 102 (81)–(84), (99)–(100)**, abstract: for `V` differentiable at `B`, a neighbourhood
`R` of `B` and a continuous linear constraint `G`, `B` is critical for the real part of
`𝔉 = c + J B + ½ (P B B - J′ (Q B B)) + V B` in `R` on its fibre iff
`J δ + ⟨δ, Δ₁ B⟩ + V′(B) δ = 0` for every `δ ∈ ker G`, `⟨δ, Δ₁ B⟩` the polarisation. -/
theorem isCriticalConfiguration_id_re_add_half_sub_add_iff {E Y Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] (c : ℂ) (J : E →L[ℂ] ℂ) (P : E →L[ℂ] E →L[ℂ] ℂ) (J' : Y →L[ℂ] ℂ)
    (Q : E →L[ℂ] E →L[ℂ] Y) {V : E → ℂ} {B : E} (hV : DifferentiableAt ℂ V B)
    (G : E →L[ℂ] Z) {R : Set E} (hR : R ∈ 𝓝 B) :
    IsCriticalConfiguration id
        (fun B ↦ (c + J B + (1 / 2 : ℂ) * (P B B - J' (Q B B)) + V B).re) G R (G B) B ↔
      ∀ δ, G δ = 0 →
        J δ + (1 / 2 : ℂ) * (P B δ + P δ B - J' (Q B δ + Q δ B)) + fderiv ℂ V B δ = 0 := by
  refine (isCriticalConfiguration_id_re_iff_forall_apply_eq_zero
    (hasFDerivAt_add_half_sub_add c J P J' Q hV.hasFDerivAt) G hR).trans
    (forall_congr' fun δ ↦ imp_congr_right fun _ ↦ ?_)
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]

/-- **CMP 102 (81)–(84), (99)–(100) on a real-linear fibre**: as
`isCriticalConfiguration_id_re_add_half_sub_add_iff`, for a real-linear constraint `M`, with the
real part of the left side of (99). -/
theorem isCriticalConfiguration_id_re_add_half_sub_add_iff_re {E Y Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (c : ℂ) (J : E →L[ℂ] ℂ) (P : E →L[ℂ] E →L[ℂ] ℂ)
    (J' : Y →L[ℂ] ℂ) (Q : E →L[ℂ] E →L[ℂ] Y) {V : E → ℂ} {B : E} (hV : DifferentiableAt ℂ V B)
    (M : E →L[ℝ] Z) {R : Set E} (hR : R ∈ 𝓝 B) :
    IsCriticalConfiguration id
        (fun B ↦ (c + J B + (1 / 2 : ℂ) * (P B B - J' (Q B B)) + V B).re) M R (M B) B ↔
      ∀ δ, M δ = 0 →
        (J δ + (1 / 2 : ℂ) * (P B δ + P δ B - J' (Q B δ + Q δ B)) + fderiv ℂ V B δ).re = 0 := by
  refine (isCriticalConfiguration_id_re_iff_forall_re_apply_eq_zero
    (hasFDerivAt_add_half_sub_add c J P J' Q hV.hasFDerivAt) M hR).trans
    (forall_congr' fun δ ↦ imp_congr_right fun _ ↦ ?_)
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]

/-- **CMP 102 (99) ⇔ (101) under `A′ = A₁ + H₁ B`**, abstract: if `⟨δ, Δ₁ HB⟩ = 0` for
`δ ∈ ker G` (the definition of `H₁`), the equation (99) at `B` on `ker G` is (101) at
`A₁ = B - HB`. -/
theorem forall_add_half_sub_add_eq_zero_iff_sub {E Y Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Zero Z]
    (J : E →L[ℂ] ℂ) (P : E →L[ℂ] E →L[ℂ] ℂ) (J' : Y →L[ℂ] ℂ) (Q : E →L[ℂ] E →L[ℂ] Y)
    (V' : E → E →L[ℂ] ℂ) (G : E → Z) {B HB : E}
    (hHB : ∀ δ, G δ = 0 → (1 / 2 : ℂ) * (P HB δ + P δ HB - J' (Q HB δ + Q δ HB)) = 0) :
    (∀ δ, G δ = 0 → J δ + (1 / 2 : ℂ) * (P B δ + P δ B - J' (Q B δ + Q δ B)) + V' B δ = 0) ↔
      ∀ δ, G δ = 0 → J δ + (1 / 2 : ℂ) * (P (B - HB) δ + P δ (B - HB) -
        J' (Q (B - HB) δ + Q δ (B - HB))) + V' (B - HB + HB) δ = 0 := by
  refine forall_congr' fun δ ↦ imp_congr_right fun hδ ↦ ?_
  have h := hHB δ hδ
  rw [sub_add_cancel]
  simp only [map_sub, map_add, _root_.sub_apply] at h ⊢
  constructor
  · intro h'
    linear_combination h' - h
  · intro h'
    linear_combination h' + h

/-- For criticality on a linear fibre the first variation only has to agree
with the three inner products along that fibre. -/
theorem isCriticalConfiguration_id_iff_sub_add_constrainedGreen_add_eq_zero_on_ker
    {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : E → ℝ} {φ : E →L[ℝ] ℝ} {A' J v HB : E} {T Δ : E →ₗ[ℝ] E}
    (hf : HasFDerivAt f φ A') (G : E →L[ℝ] Y)
    (hφ : ∀ δ, G δ = 0 → φ δ = ⟪δ, J⟫_ℝ + ⟪δ, Δ A'⟫_ℝ + ⟪δ, v⟫_ℝ)
    {R : Set E} (hR : R ∈ 𝓝 A')
    (hpos : (LinearMap.ker G.toLinearMap).IsPosOn T)
    (hΔ : ∀ h ∈ LinearMap.ker G.toLinearMap, T h = Δ h) (hHB : G HB = G A')
    (hHΔ : ∀ δ ∈ LinearMap.ker G.toLinearMap, ⟪δ, Δ HB⟫_ℝ = 0) :
    IsCriticalConfiguration id f G R (G A') A' ↔
      A' - HB + (LinearMap.ker G.toLinearMap).constrainedGreen T hpos J +
        (LinearMap.ker G.toLinearMap).constrainedGreen T hpos v = 0 := by
  have hK : A' - HB ∈ LinearMap.ker G.toLinearMap := by
    change G (A' - HB) = 0
    rw [map_sub, hHB, sub_self]
  rw [isCriticalConfiguration_id_iff_forall_apply_eq_zero hf G hR,
    ← Submodule.mem_and_forall_inner_add_eq_zero_iff_add_constrainedGreen_add_eq_zero hpos hΔ
      (A' - HB) J v]
  refine ⟨fun h ↦ ⟨hK, fun δ hδ ↦ ?_⟩, fun h δ hδ ↦ ?_⟩
  · have h1 := h δ (LinearMap.mem_ker.1 hδ)
    rw [hφ δ (LinearMap.mem_ker.1 hδ)] at h1
    rw [map_sub, inner_sub_right, hHΔ δ hδ, sub_zero]
    exact h1
  · have h1 := h.2 δ (LinearMap.mem_ker.2 hδ)
    rw [map_sub, inner_sub_right, hHΔ δ (LinearMap.mem_ker.2 hδ), sub_zero] at h1
    rw [hφ δ hδ]
    exact h1

/-- **Reduction of CMP 102 (101)–(111)** to its premises: for `f′(A′) δ = ⟪δ, J⟫ + ⟪δ, Δ A′⟫ +
⟪δ, v⟫` (84), `T` positive on `K = ker G` and equal to `Δ` there, and `HB` with the data of `A′`
and `⟪δ, Δ HB⟫ = 0` on `K` (the definition of `H₁ B`), `A′` is critical on its fibre iff
`A₁ = A′ - HB` solves (111),
`A₁ + 𝔊 J + 𝔊 v = 0` (`𝔊` the constrained Green operator of `T` on `K`). -/
theorem isCriticalConfiguration_id_iff_sub_add_constrainedGreen_add_eq_zero {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : E → ℝ} {φ : E →L[ℝ] ℝ} {A' J v HB : E} {T Δ : E →ₗ[ℝ] E}
    (hf : HasFDerivAt f φ A') (hφ : ∀ δ, φ δ = ⟪δ, J⟫_ℝ + ⟪δ, Δ A'⟫_ℝ + ⟪δ, v⟫_ℝ)
    (G : E →L[ℝ] Y) {R : Set E} (hR : R ∈ 𝓝 A')
    (hpos : (LinearMap.ker G.toLinearMap).IsPosOn T)
    (hΔ : ∀ h ∈ LinearMap.ker G.toLinearMap, T h = Δ h) (hHB : G HB = G A')
    (hHΔ : ∀ δ ∈ LinearMap.ker G.toLinearMap, ⟪δ, Δ HB⟫_ℝ = 0) :
    IsCriticalConfiguration id f G R (G A') A' ↔
      A' - HB + (LinearMap.ker G.toLinearMap).constrainedGreen T hpos J +
        (LinearMap.ker G.toLinearMap).constrainedGreen T hpos v = 0 :=
  isCriticalConfiguration_id_iff_sub_add_constrainedGreen_add_eq_zero_on_ker hf G
    (fun δ _ ↦ hφ δ) hR hpos hΔ hHB hHΔ

/-- **CMP 102 (104)** from (77) and (103): the translation by `HB` with `‖HB‖ < ε₃` maps the ball
of radius `ε₃` into the ball of radius `2 ε₃`, and the ball of radius `2 ε₃` into that of
radius `3 ε₃`. -/
theorem norm_sub_lt_two_mul_and_norm_add_lt_three_mul {E : Type*} [SeminormedAddCommGroup E]
    {HB : E} {ε₃ : ℝ} (hHB : ‖HB‖ < ε₃) :
    (∀ A' : E, ‖A'‖ < ε₃ → ‖A' - HB‖ < 2 * ε₃) ∧
      ∀ A₁ : E, ‖A₁‖ < 2 * ε₃ → ‖A₁ + HB‖ < 3 * ε₃ := by
  refine ⟨fun A' h ↦ ?_, fun A₁ h ↦ ?_⟩
  · linarith [norm_sub_le A' HB]
  · linarith [norm_add_le A₁ HB]

/-- **Witness of `isCriticalConfiguration_id_iff_sub_add_constrainedGreen_add_eq_zero`**, all its
premises together on `ℂ` as a real inner product space: `G = Im` (`K = ℝ`), `T = 1`,
`Δ = 1 + Im(·) i ≠ T`, `A′ = 1 + i`, `HB = i` with the data of `A′` and `Δ HB = 2 i ⊥ K`,
`J = -1 + i`, `v = 0` and the affine functional `f = ⟪J + Δ A′ + v, ·⟫`; then `A′` is critical on
its fibre. Exercises: (i) PREMISE SATISFIABILITY, with `K` proper, `Δ ≠ T`, `HB ≠ 0` and
`A₁ = 1 ≠ 0`; nothing is claimed about the lattice instance. -/
theorem exists_isCriticalConfiguration_id_sub_add_constrainedGreen_witness :
    ∃ (_ : (LinearMap.ker Complex.imLm).IsPosOn (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) (Δ : ℂ →ₗ[ℝ] ℂ)
      (A' J HB : ℂ),
      (∀ h ∈ LinearMap.ker Complex.imLm, (LinearMap.id : ℂ →ₗ[ℝ] ℂ) h = Δ h) ∧
      Δ ≠ LinearMap.id ∧ Complex.imCLM HB = Complex.imCLM A' ∧ HB ≠ 0 ∧ A' - HB ≠ 0 ∧
      (∀ δ ∈ LinearMap.ker Complex.imLm, ⟪δ, Δ HB⟫_ℝ = 0) ∧
      HasFDerivAt (fun x ↦ innerSL ℝ (J + Δ A' + 0) x) (innerSL ℝ (J + Δ A' + 0)) A' ∧
      (∀ δ, innerSL ℝ (J + Δ A' + 0) δ = ⟪δ, J⟫_ℝ + ⟪δ, Δ A'⟫_ℝ + ⟪δ, (0 : ℂ)⟫_ℝ) ∧
      IsCriticalConfiguration id (fun x ↦ innerSL ℝ (J + Δ A' + 0) x) Complex.imCLM Set.univ
        (Complex.imCLM A') A' := by
  have hker : ∀ z : ℂ, z ∈ LinearMap.ker Complex.imLm ↔ z.im = 0 := fun _ ↦ Iff.rfl
  have hpos : (LinearMap.ker Complex.imLm).IsPosOn (LinearMap.id : ℂ →ₗ[ℝ] ℂ) :=
    fun h _ hh ↦ by simpa only [LinearMap.id_apply] using real_inner_self_pos.2 hh
  have hΔ : ∀ h ∈ LinearMap.ker Complex.imLm, (LinearMap.id : ℂ →ₗ[ℝ] ℂ) h =
      (LinearMap.id + Complex.imLm.smulRight Complex.I : ℂ →ₗ[ℝ] ℂ) h := by
    intro h hh
    rw [hker] at hh
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, Complex.imLm_coe, hh, zero_smul,
      add_zero]
  have hHΔ : ∀ δ ∈ LinearMap.ker Complex.imLm,
      ⟪δ, (LinearMap.id + Complex.imLm.smulRight Complex.I : ℂ →ₗ[ℝ] ℂ) Complex.I⟫_ℝ = 0 := by
    intro δ hδ
    rw [hker] at hδ
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, Complex.imLm_coe, Complex.I_im, one_smul,
      LinearMap.id_apply, Complex.inner]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, hδ]
    ring
  have hHB : Complex.imCLM Complex.I = Complex.imCLM (1 + Complex.I) := by
    rw [Complex.imCLM_apply, Complex.imCLM_apply, Complex.add_im, Complex.one_im, zero_add]
  have hA₁ : (1 + Complex.I - Complex.I : ℂ) = 1 := add_sub_cancel_right 1 Complex.I
  have h1K : (1 : ℂ) ∈ LinearMap.ker Complex.imLm := by rw [hker, Complex.one_im]
  have hsol : (1 + Complex.I - Complex.I : ℂ) +
      (LinearMap.ker Complex.imLm).constrainedGreen LinearMap.id hpos (-1 + Complex.I) +
      (LinearMap.ker Complex.imLm).constrainedGreen LinearMap.id hpos 0 = 0 := by
    rw [hA₁]
    refine (Submodule.mem_and_forall_inner_add_eq_zero_iff_add_constrainedGreen_add_eq_zero hpos
      hΔ 1 _ _).1 ⟨h1K, fun δ hδ ↦ ?_⟩
    rw [hker] at hδ
    rw [← hΔ 1 h1K, LinearMap.id_apply, inner_zero_right, Complex.inner, Complex.inner]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im, hδ]
    ring
  have hf := (innerSL ℝ ((-1 + Complex.I) +
    (LinearMap.id + Complex.imLm.smulRight Complex.I : ℂ →ₗ[ℝ] ℂ) (1 + Complex.I) + 0)).hasFDerivAt
      (x := 1 + Complex.I)
  have hφ : ∀ δ : ℂ, innerSL ℝ ((-1 + Complex.I) +
      (LinearMap.id + Complex.imLm.smulRight Complex.I : ℂ →ₗ[ℝ] ℂ) (1 + Complex.I) + 0) δ =
      ⟪δ, -1 + Complex.I⟫_ℝ + ⟪δ, (LinearMap.id + Complex.imLm.smulRight Complex.I : ℂ →ₗ[ℝ] ℂ)
        (1 + Complex.I)⟫_ℝ + ⟪δ, (0 : ℂ)⟫_ℝ := fun δ ↦ by
    rw [innerSL_apply_apply, real_inner_comm δ]
    simp only [inner_add_right]
  refine ⟨hpos, LinearMap.id + Complex.imLm.smulRight Complex.I, 1 + Complex.I, -1 + Complex.I,
    Complex.I, hΔ, fun h ↦ ?_, hHB, Complex.I_ne_zero, by rw [hA₁]; exact one_ne_zero, hHΔ, hf,
    hφ, (isCriticalConfiguration_id_iff_sub_add_constrainedGreen_add_eq_zero hf hφ
      Complex.imCLM Filter.univ_mem hpos hΔ hHB hHΔ).2 hsol⟩
  have h1 := LinearMap.congr_fun h Complex.I
  rw [LinearMap.add_apply, LinearMap.smulRight_apply, Complex.imLm_coe, Complex.I_im, one_smul,
    LinearMap.id_apply] at h1
  have h2 : Complex.I = 0 := by linear_combination h1
  exact Complex.I_ne_zero h2

/-- In the symmetric case the constrained Green operator also determines
the orthogonal offset. Only the first variation along the kernel is needed. -/
theorem isCriticalConfiguration_id_iff_constrainedGreen_add_eq_zero_on_ker_of_isSymmetric
    {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : E → ℝ} {φ : E →L[ℝ] ℝ} {A' J v : E} {T Δ : E →ₗ[ℝ] E}
    (hf : HasFDerivAt f φ A') (G : E →L[ℝ] Y)
    (hφ : ∀ δ, G δ = 0 → φ δ = ⟪δ, J⟫_ℝ + ⟪δ, Δ A'⟫_ℝ + ⟪δ, v⟫_ℝ)
    {R : Set E} (hR : R ∈ 𝓝 A') (hT : T.IsSymmetric) (hΔs : Δ.IsSymmetric)
    (hpos : (LinearMap.ker G.toLinearMap).IsPosOn T)
    (hΔ : ∀ h ∈ LinearMap.ker G.toLinearMap, T h = Δ h) :
    (∀ HB : E, (G HB = G A' ∧ ∀ δ ∈ LinearMap.ker G.toLinearMap, ⟪δ, Δ HB⟫_ℝ = 0) ↔
        HB = A' - (LinearMap.ker G.toLinearMap).constrainedGreen T hpos (T A')) ∧
      (IsCriticalConfiguration id f G R (G A') A' ↔
        ((LinearMap.ker G.toLinearMap).constrainedGreen T hpos (T A') : E) +
          (LinearMap.ker G.toLinearMap).constrainedGreen T hpos J +
          (LinearMap.ker G.toLinearMap).constrainedGreen T hpos v = 0) := by
  have h0 : G ((LinearMap.ker G.toLinearMap).constrainedGreen T hpos (T A')) = 0 :=
    ((LinearMap.ker G.toLinearMap).constrainedGreen T hpos (T A')).2
  have hHB : G (A' - (LinearMap.ker G.toLinearMap).constrainedGreen T hpos (T A')) = G A' := by
    rw [map_sub, h0, sub_zero]
  have hHΔ : ∀ δ ∈ LinearMap.ker G.toLinearMap,
      ⟪δ, Δ (A' - (LinearMap.ker G.toLinearMap).constrainedGreen T hpos (T A'))⟫_ℝ = 0 :=
    fun δ hδ ↦ Submodule.inner_apply_sub_constrainedGreen_apply_eq_zero_of_eqOn hT hΔs hpos hΔ hδ A'
  refine ⟨fun HB ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ?_⟩
  · refine Submodule.eq_sub_constrainedGreen_apply_of_sub_mem hpos ?_ fun δ hδ ↦ ?_
    · change G (A' - HB) = 0
      rw [map_sub, h.1, sub_self]
    · rw [← hT δ, hΔ δ hδ, hΔs δ]
      exact h.2 δ hδ
  · subst h
    exact ⟨hHB, hHΔ⟩
  · rw [isCriticalConfiguration_id_iff_sub_add_constrainedGreen_add_eq_zero_on_ker hf G hφ hR
      hpos hΔ hHB hHΔ, sub_sub_cancel]

/-- **Reduction of CMP 102 (101)–(111), `H₁ B` constructed**: for `f′(A′) δ = ⟪δ, J⟫ + ⟪δ, Δ A′⟫ +
⟪δ, v⟫` (84), `T` and `Δ` symmetric, `T` positive on `K = ker G` and equal to `Δ` there, the
vectors with the data of `A′` and `⟪δ, Δ HB⟫ = 0` on `K` (the definition of `H₁ B`) are exactly
`HB = A′ - 𝔓 A′`, `𝔓 = 𝔊 ∘ T`, and `A′` is critical on its fibre iff `A₁ = 𝔓 A′` solves (111). -/
theorem isCriticalConfiguration_id_iff_constrainedGreen_add_eq_zero_of_isSymmetric {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : E → ℝ} {φ : E →L[ℝ] ℝ} {A' J v : E} {T Δ : E →ₗ[ℝ] E}
    (hf : HasFDerivAt f φ A') (hφ : ∀ δ, φ δ = ⟪δ, J⟫_ℝ + ⟪δ, Δ A'⟫_ℝ + ⟪δ, v⟫_ℝ)
    (G : E →L[ℝ] Y) {R : Set E} (hR : R ∈ 𝓝 A') (hT : T.IsSymmetric) (hΔs : Δ.IsSymmetric)
    (hpos : (LinearMap.ker G.toLinearMap).IsPosOn T)
    (hΔ : ∀ h ∈ LinearMap.ker G.toLinearMap, T h = Δ h) :
    (∀ HB : E, (G HB = G A' ∧ ∀ δ ∈ LinearMap.ker G.toLinearMap, ⟪δ, Δ HB⟫_ℝ = 0) ↔
        HB = A' - (LinearMap.ker G.toLinearMap).constrainedGreen T hpos (T A')) ∧
      (IsCriticalConfiguration id f G R (G A') A' ↔
        ((LinearMap.ker G.toLinearMap).constrainedGreen T hpos (T A') : E) +
          (LinearMap.ker G.toLinearMap).constrainedGreen T hpos J +
          (LinearMap.ker G.toLinearMap).constrainedGreen T hpos v = 0) :=
  isCriticalConfiguration_id_iff_constrainedGreen_add_eq_zero_on_ker_of_isSymmetric hf G
    (fun δ _ ↦ hφ δ) hR hT hΔs hpos hΔ

/-- **CMP 102 (113)–(114)**: a restriction `P ε₂ ε₃` that is downward closed (`ε₃` sufficiently
small) holds for some `ε₂, ε₃` with (113) iff `B₃ ε₁ ≤ ε₀` and it holds at the choice (114)
`ε₂ = B₁ (ε₀ + C₁ ε₁)`, `ε₃ = 4 ε₂`: restrictions on `ε₃` become restrictions on `ε₀, ε₁`, and
(114) gives the weakest ones. -/
theorem exists_mul_add_le_and_le_div_four_and_iff {B₁ B₃ C₁ ε₀ ε₁ : ℝ} {P : ℝ → ℝ → Prop}
    (hP : ∀ ε₂ ε₃ ε₂' ε₃', ε₂' ≤ ε₂ → ε₃' ≤ ε₃ → P ε₂ ε₃ → P ε₂' ε₃') :
    (∃ ε₂ ε₃, (B₃ * ε₁ ≤ ε₀ ∧ B₁ * (ε₀ + C₁ * ε₁) ≤ ε₂ ∧ ε₂ ≤ ε₃ / 4) ∧ P ε₂ ε₃) ↔
      B₃ * ε₁ ≤ ε₀ ∧ P (B₁ * (ε₀ + C₁ * ε₁)) (4 * (B₁ * (ε₀ + C₁ * ε₁))) := by
  constructor
  · rintro ⟨ε₂, ε₃, ⟨h₀, h₂, h₃⟩, h⟩
    exact ⟨h₀, hP ε₂ ε₃ _ _ h₂ (by linarith) h⟩
  · rintro ⟨h₀, h⟩
    exact ⟨B₁ * (ε₀ + C₁ * ε₁), 4 * (B₁ * (ε₀ + C₁ * ε₁)), ⟨h₀, le_rfl, by linarith⟩, h⟩

/-- **CMP 102 (113)–(114) under `ε₃ ≤ a`**: some `ε₂` and `ε₃ ≤ a` satisfy (113) iff `B₃ ε₁ ≤ ε₀`
and `4 B₁ (ε₀ + C₁ ε₁) ≤ a`. -/
theorem exists_mul_add_le_and_le_div_four_and_le_iff {B₁ B₃ C₁ ε₀ ε₁ : ℝ} (a : ℝ) :
    (∃ ε₂ ε₃, (B₃ * ε₁ ≤ ε₀ ∧ B₁ * (ε₀ + C₁ * ε₁) ≤ ε₂ ∧ ε₂ ≤ ε₃ / 4) ∧ ε₃ ≤ a) ↔
      B₃ * ε₁ ≤ ε₀ ∧ 4 * (B₁ * (ε₀ + C₁ * ε₁)) ≤ a :=
  exists_mul_add_le_and_le_div_four_and_iff (P := fun _ ε₃ ↦ ε₃ ≤ a)
    fun _ _ _ _ _ h h' ↦ h.trans h'

/-- **Witness of `isCriticalConfiguration_id_iff_constrainedGreen_add_eq_zero_of_isSymmetric`**,
all its premises together on `ℂ` as a real inner product space: `G = Im` (`K = ℝ`), `T = 1`,
`Δ = 1 + Im(·) i` (symmetric, `≠ T`), `A′ = 1 + i ∉ K`, `J = -1 + i`, `v = 0` and
`f = ⟪J + Δ A′ + v, ·⟫`; then `𝔓 A′ = 1` and `A′` is critical on its fibre. Exercises: (i) PREMISE
SATISFIABILITY, with `K` proper, `Δ ≠ T` and `A′ ∉ K`; nothing is claimed about the lattice
instance. -/
theorem exists_isCriticalConfiguration_id_constrainedGreen_add_eq_zero_witness :
    ∃ (hpos : (LinearMap.ker Complex.imLm).IsPosOn (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) (Δ : ℂ →ₗ[ℝ] ℂ)
      (A' J : ℂ),
      (LinearMap.id : ℂ →ₗ[ℝ] ℂ).IsSymmetric ∧ Δ.IsSymmetric ∧
      (∀ h ∈ LinearMap.ker Complex.imLm, (LinearMap.id : ℂ →ₗ[ℝ] ℂ) h = Δ h) ∧
      Δ ≠ LinearMap.id ∧ A' ∉ LinearMap.ker Complex.imLm ∧
      HasFDerivAt (fun x ↦ innerSL ℝ (J + Δ A' + 0) x) (innerSL ℝ (J + Δ A' + 0)) A' ∧
      (∀ δ, innerSL ℝ (J + Δ A' + 0) δ = ⟪δ, J⟫_ℝ + ⟪δ, Δ A'⟫_ℝ + ⟪δ, (0 : ℂ)⟫_ℝ) ∧
      ((LinearMap.ker Complex.imLm).constrainedGreen LinearMap.id hpos
        ((LinearMap.id : ℂ →ₗ[ℝ] ℂ) A') : ℂ) = 1 ∧
      IsCriticalConfiguration id (fun x ↦ innerSL ℝ (J + Δ A' + 0) x) Complex.imCLM Set.univ
        (Complex.imCLM A') A' := by
  have hker : ∀ z : ℂ, z ∈ LinearMap.ker Complex.imLm ↔ z.im = 0 := fun _ ↦ Iff.rfl
  have hpos : (LinearMap.ker Complex.imLm).IsPosOn (LinearMap.id : ℂ →ₗ[ℝ] ℂ) :=
    fun h _ hh ↦ by simpa only [LinearMap.id_apply] using real_inner_self_pos.2 hh
  have hΔ : ∀ h ∈ LinearMap.ker Complex.imLm, (LinearMap.id : ℂ →ₗ[ℝ] ℂ) h =
      (LinearMap.id + Complex.imLm.smulRight Complex.I : ℂ →ₗ[ℝ] ℂ) h := by
    intro h hh
    rw [hker] at hh
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, Complex.imLm_coe, hh, zero_smul,
      add_zero]
  have hΔs : (LinearMap.id + Complex.imLm.smulRight Complex.I : ℂ →ₗ[ℝ] ℂ).IsSymmetric := by
    intro x y
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
      LinearMap.smulRight_apply, Complex.imLm_coe, LinearMap.id_apply, LinearMap.id_apply,
      Complex.inner, Complex.inner]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      Complex.smul_re, Complex.smul_im, Complex.I_re, Complex.I_im, smul_eq_mul]
    ring
  have h1K : (1 : ℂ) ∈ LinearMap.ker Complex.imLm := by rw [hker, Complex.one_im]
  have hm1K : (-1 : ℂ) ∈ LinearMap.ker Complex.imLm := by
    rw [hker, Complex.neg_im, Complex.one_im, neg_zero]
  have hG1 : ((LinearMap.ker Complex.imLm).constrainedGreen LinearMap.id hpos
      ((LinearMap.id : ℂ →ₗ[ℝ] ℂ) (1 + Complex.I)) : ℂ) = 1 :=
    Submodule.constrainedGreen_eq hpos h1K fun δ hδ ↦ by
      rw [hker] at hδ
      rw [LinearMap.id_apply, LinearMap.id_apply, Complex.inner, Complex.inner]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, hδ]
      ring
  have hGJ : ((LinearMap.ker Complex.imLm).constrainedGreen LinearMap.id hpos
      (-1 + Complex.I) : ℂ) = -1 :=
    Submodule.constrainedGreen_eq hpos hm1K fun δ hδ ↦ by
      rw [hker] at hδ
      rw [LinearMap.id_apply, Complex.inner, Complex.inner]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.conj_re,
        Complex.conj_im, hδ]
      ring
  have hG0 : ((LinearMap.ker Complex.imLm).constrainedGreen LinearMap.id hpos 0 : ℂ) = 0 := by
    rw [map_zero, Submodule.coe_zero]
  have hsol : ((LinearMap.ker Complex.imLm).constrainedGreen LinearMap.id hpos
      ((LinearMap.id : ℂ →ₗ[ℝ] ℂ) (1 + Complex.I)) : ℂ) +
      (LinearMap.ker Complex.imLm).constrainedGreen LinearMap.id hpos (-1 + Complex.I) +
      (LinearMap.ker Complex.imLm).constrainedGreen LinearMap.id hpos 0 = 0 := by
    rw [hG1, hGJ, hG0]
    norm_num
  have hf := (innerSL ℝ ((-1 + Complex.I) +
    (LinearMap.id + Complex.imLm.smulRight Complex.I : ℂ →ₗ[ℝ] ℂ) (1 + Complex.I) + 0)).hasFDerivAt
      (x := 1 + Complex.I)
  have hφ : ∀ δ : ℂ, innerSL ℝ ((-1 + Complex.I) +
      (LinearMap.id + Complex.imLm.smulRight Complex.I : ℂ →ₗ[ℝ] ℂ) (1 + Complex.I) + 0) δ =
      ⟪δ, -1 + Complex.I⟫_ℝ + ⟪δ, (LinearMap.id + Complex.imLm.smulRight Complex.I : ℂ →ₗ[ℝ] ℂ)
        (1 + Complex.I)⟫_ℝ + ⟪δ, (0 : ℂ)⟫_ℝ := fun δ ↦ by
    rw [innerSL_apply_apply, real_inner_comm δ]
    simp only [inner_add_right]
  refine ⟨hpos, LinearMap.id + Complex.imLm.smulRight Complex.I, 1 + Complex.I, -1 + Complex.I,
    LinearMap.IsSymmetric.id, hΔs, hΔ, fun h ↦ ?_, ?_, hf, hφ, hG1,
    ((isCriticalConfiguration_id_iff_constrainedGreen_add_eq_zero_of_isSymmetric hf hφ
      Complex.imCLM Filter.univ_mem LinearMap.IsSymmetric.id hΔs hpos hΔ).2).2 hsol⟩
  · have h1 := LinearMap.congr_fun h Complex.I
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, Complex.imLm_coe, Complex.I_im, one_smul,
      LinearMap.id_apply] at h1
    have h2 : Complex.I = 0 := by linear_combination h1
    exact Complex.I_ne_zero h2
  · rw [hker, Complex.add_im, Complex.one_im, Complex.I_im]
    norm_num

end LatticeGauge

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

open Metric in
/-- Uniform analytic radius and critical equations (99)–(102) for bounded lifts.
The radius depends on the lift bound and the chart estimates alone. The linear constraint
is arbitrary, so it can also impose membership in the complexified colour space.
The argument uses no right-inverse identity on ambient fields. -/
theorem exists_isCriticalConfiguration_re_iff_of_norm_le
    {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (B : ℝ) :
    ∃ r αs ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ {η : Type*} [Fintype η]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) η A),
        (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        ∀ H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
          ‖H‖ ≤ B →
          let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
          ∀ (τ : A →L[ℂ] ℂ) (P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ),
          let Act := weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
            (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
            (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
              (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
            Act 0 - fderiv ℂ Act 0 (T B) -
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
          AnalyticOnNhd ℂ Dl (ball 0 r) ∧ AnalyticOnNhd ℂ V (ball 0 r) ∧
          AnalyticOnNhd ℂ (fderiv ℂ V) (ball 0 r) ∧
          ∀ {Zc : Type*} [NormedAddCommGroup Zc] [NormedSpace ℂ Zc] (G : ScaledSup S →L[ℂ] Zc)
            (ε₃ : ℝ), ε₃ ≤ r → ∀ A' : ScaledSup S, ‖A'‖ < ε₃ →
            (IsCriticalConfiguration id (fun B ↦ (Act 0 + fderiv ℂ Act 0 (T B) +
                (1 / 2 : ℂ) * (P (T B) (T B) -
                  fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) + V B).re)
                G (Metric.ball 0 ε₃) (G A') A' ↔
              ∀ δ, G δ = 0 → fderiv ℂ Act 0 (T δ) + (1 / 2 : ℂ) * (P (T A') (T δ) +
                P (T δ) (T A') - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 A' δ +
                  fderiv ℂ (fderiv ℂ Φ) 0 δ A')))) + fderiv ℂ V A' δ = 0) ∧
            (∀ {Zr : Type*} [NormedAddCommGroup Zr] [NormedSpace ℝ Zr]
              (M : ScaledSup S →L[ℝ] Zr), IsCriticalConfiguration id (fun B ↦ (Act 0 +
                fderiv ℂ Act 0 (T B) + (1 / 2 : ℂ) * (P (T B) (T B) -
                  fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) + V B).re)
                M (Metric.ball 0 ε₃) (M A') A' ↔
              ∀ δ, M δ = 0 → (fderiv ℂ Act 0 (T δ) + (1 / 2 : ℂ) * (P (T A') (T δ) +
                P (T δ) (T A') - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 A' δ +
                  fderiv ℂ (fderiv ℂ Φ) 0 δ A')))) + fderiv ℂ V A' δ).re = 0) ∧
            ∀ HB : ScaledSup S, G HB = G A' → ‖HB‖ < ε₃ →
              (∀ δ, G δ = 0 → (1 / 2 : ℂ) * (P (T HB) (T δ) + P (T δ) (T HB) -
                fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 HB δ +
                  fderiv ℂ (fderiv ℂ Φ) 0 δ HB)))) = 0) →
              IsCriticalConfiguration id (fun B ↦ (Act 0 + fderiv ℂ Act 0 (T B) +
                (1 / 2 : ℂ) * (P (T B) (T B) -
                  fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) + V B).re)
                G (Metric.ball 0 ε₃) (G A') A' →
              G (A' - HB) = 0 ∧ ‖A' - HB‖ < 2 * ε₃ ∧
              ∀ δ, G δ = 0 → fderiv ℂ Act 0 (T δ) + (1 / 2 : ℂ) * (P (T (A' - HB)) (T δ) +
                P (T δ) (T (A' - HB)) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 (A' - HB) δ +
                  fderiv ℂ (fderiv ℂ Φ) 0 δ (A' - HB))))) + fderiv ℂ V (A' - HB + HB) δ = 0 := by
  obtain ⟨αs, hαs, C, hC, ρ, hρ, νs, ϱs, h⟩ :=
    exists_norm_structureNewCoordC_sub_fderiv_le_of_layer (ι := ι) (A := A) hL
  let M := |B| + 1
  have hM : 0 < M := by unfold M; positivity
  let r := min (ρ / 4) (1 / (18 * C * M + 1))
  have hr : 0 < r := by unfold r; positivity
  have hrρ : 4 * r ≤ ρ := by linarith [show r ≤ ρ / 4 from min_le_left _ _]
  have hrC : 18 * C * M * r ≤ 1 := by
    have hu : r * (18 * C * M + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 18 * C * M + 1)).1 (min_le_right _ _)
    linarith
  refine ⟨r, αs, ϱs, νs, hr, hαs, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs' hW η _ S hS ↦ ?_⟩
  intro Φ H hH Dl τ P Act T V
  obtain ⟨hΦ, hΦb⟩ := h N K Mc hN ϱ Ω hΩ hϱ W α hα hαs' hW η S hS
  have hCan : AnalyticOnNhd ℂ (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (ball 0 (4 * r)) :=
    fun z hz ↦ (hΦ z (ball_subset_ball hrρ hz)).sub ((fderiv ℂ Φ 0).analyticAt z)
  have hHM : ‖H‖ ≤ M := hH.trans ((le_abs_self B).trans (by unfold M; linarith))
  have hDl : AnalyticOnNhd ℂ Dl (ball 0 r) :=
    (linearizingMap_spec_of_norm_le_mul_sq H hr hC hM hCan
      (fun z hz ↦ hΦb z (ball_subset_ball hrρ hz)) hHM hrC).1
  have hV : AnalyticOnNhd ℂ V (ball 0 r) ∧ AnalyticOnNhd ℂ (fderiv ℂ V) (ball 0 r) :=
    analyticOnNhd_weightedWilsonActionC_bilinear_comp_sub_sub_quadratic (Pi.single · 1)
      τ (fun _ ↦ 1) W T H (fderiv ℂ (fderiv ℂ Φ) 0) P hDl
  refine ⟨hDl, hV.1, hV.2, ?_⟩
  intro Zc _ _ G ε₃ hε₃ A' hA'
  have hVd : DifferentiableAt ℂ V A' :=
    (hV.1 A' (mem_ball_zero_iff.2 (hA'.trans_le hε₃))).differentiableAt
  have key := isCriticalConfiguration_id_re_add_half_sub_add_iff (Act 0)
    ((fderiv ℂ Act 0).comp T) (P.bilinearComp T T) ((fderiv ℂ Act 0).comp (T.comp H))
    (fderiv ℂ (fderiv ℂ Φ) 0) hVd G (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hA'))
  refine ⟨key, fun M ↦ isCriticalConfiguration_id_re_add_half_sub_add_iff_re (Act 0)
    ((fderiv ℂ Act 0).comp T) (P.bilinearComp T T) ((fderiv ℂ Act 0).comp (T.comp H))
    (fderiv ℂ (fderiv ℂ Φ) 0) hVd M (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hA')),
    fun HB hHB hHBr hHΔ hcrit ↦ ⟨by rw [map_sub, hHB, sub_self],
    (norm_sub_lt_two_mul_and_norm_add_lt_three_mul hHBr).1 A' hA', ?_⟩⟩
  exact (forall_add_half_sub_add_eq_zero_iff_sub ((fderiv ℂ Act 0).comp T) (P.bilinearComp T T)
    ((fderiv ℂ Act 0).comp (T.comp H)) (fderiv ℂ (fderiv ℂ Φ) 0) (fderiv ℂ V) G (B := A')
    (HB := HB) hHΔ).1 (key.1 hcrit)

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- **CMP 102 (99)–(100) at the lift of `H_π`, in the norm (43)**: in the regime of
`exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad`, for the functional (81)
`𝔉 = 𝒜(0) + J(T A) + ½ (Δ_π(A, A) - J(T H C⁽²⁾(A, A))) + V(A)`, every continuous linear
constraint `G` (e.g. the rows (75) and (76)) and every ball (77) of radius `ε₃ ≤ r`, `A′` is
critical for `Re 𝔉` on its fibre iff `J(T δ) + ⟨δ, Δ₁ A′⟩ + V′(A′) δ = 0` on `ker G` (its real
part on `ker M`, for a real-linear `M`); and for `HB` with the data of `A′`, `‖HB‖ < ε₃` and
`⟨δ, Δ₁ HB⟩ = 0` on `ker G`, a critical `A′` gives (101), (102) and (104) for `A₁ = A′ - HB`. -/
theorem exists_isCriticalConfiguration_re_iff_covariantGrad
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r αs ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let Act := weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          let H := retainedLift S b (retainedBonds L N K Ω) H₀
          let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
            (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
            (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
              (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
            Act 0 - fderiv ℂ Act 0 (T B) -
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
          ∀ {Zc : Type*} [NormedAddCommGroup Zc] [NormedSpace ℂ Zc] (G : ScaledSup S →L[ℂ] Zc)
            (ε₃ : ℝ), ε₃ ≤ r → ∀ A' : ScaledSup S, ‖A'‖ < ε₃ →
            (IsCriticalConfiguration id (fun B ↦ (Act 0 + fderiv ℂ Act 0 (T B) +
                (1 / 2 : ℂ) * (P (T B) (T B) -
                  fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) + V B).re)
                G (Metric.ball 0 ε₃) (G A') A' ↔
              ∀ δ, G δ = 0 → fderiv ℂ Act 0 (T δ) + (1 / 2 : ℂ) * (P (T A') (T δ) +
                P (T δ) (T A') - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 A' δ +
                  fderiv ℂ (fderiv ℂ Φ) 0 δ A')))) + fderiv ℂ V A' δ = 0) ∧
            (∀ {Zr : Type*} [NormedAddCommGroup Zr] [NormedSpace ℝ Zr]
              (M : ScaledSup S →L[ℝ] Zr), IsCriticalConfiguration id (fun B ↦ (Act 0 +
                fderiv ℂ Act 0 (T B) + (1 / 2 : ℂ) * (P (T B) (T B) -
                  fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) + V B).re)
                M (Metric.ball 0 ε₃) (M A') A' ↔
              ∀ δ, M δ = 0 → (fderiv ℂ Act 0 (T δ) + (1 / 2 : ℂ) * (P (T A') (T δ) +
                P (T δ) (T A') - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 A' δ +
                  fderiv ℂ (fderiv ℂ Φ) 0 δ A')))) + fderiv ℂ V A' δ).re = 0) ∧
            ∀ HB : ScaledSup S, G HB = G A' → ‖HB‖ < ε₃ →
              (∀ δ, G δ = 0 → (1 / 2 : ℂ) * (P (T HB) (T δ) + P (T δ) (T HB) -
                fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 HB δ +
                  fderiv ℂ (fderiv ℂ Φ) 0 δ HB)))) = 0) →
              IsCriticalConfiguration id (fun B ↦ (Act 0 + fderiv ℂ Act 0 (T B) +
                (1 / 2 : ℂ) * (P (T B) (T B) -
                  fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) + V B).re)
                G (Metric.ball 0 ε₃) (G A') A' →
              G (A' - HB) = 0 ∧ ‖A' - HB‖ < 2 * ε₃ ∧
              ∀ δ, G δ = 0 → fderiv ℂ Act 0 (T δ) + (1 / 2 : ℂ) * (P (T (A' - HB)) (T δ) +
                P (T δ) (T (A' - HB)) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 (A' - HB) δ +
                  fderiv ℂ (fderiv ℂ Φ) 0 δ (A' - HB))))) + fderiv ℂ V (A' - HB + HB) δ = 0 := by
  refine (exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad (ι := ι) b τ htr hb
    hL ha proj hproj).elim fun r h ↦ h.elim fun _a₃ h ↦ h.elim fun αs h ↦
      h.elim fun _C₄ h ↦ h.elim fun ϱs h ↦ h.elim fun νs h ↦ ?_
  refine ⟨r, αs, ϱs, νs, h.1, h.2.2.1, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q'
    hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V Zc _ _ G ε₃ hε₃ A' hA'
  have h4 := h.2.2.2.2 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀
    hH₀ S hS P hP
  have hVd : DifferentiableAt ℂ V A' :=
    (h4.1 A' (mem_ball_zero_iff.2 (hA'.trans_le hε₃))).differentiableAt
  have key := isCriticalConfiguration_id_re_add_half_sub_add_iff (Act 0)
    ((fderiv ℂ Act 0).comp T) (P.bilinearComp T T) ((fderiv ℂ Act 0).comp (T.comp H))
    (fderiv ℂ (fderiv ℂ Φ) 0) hVd G (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hA'))
  refine ⟨key, fun M ↦ isCriticalConfiguration_id_re_add_half_sub_add_iff_re (Act 0)
    ((fderiv ℂ Act 0).comp T) (P.bilinearComp T T) ((fderiv ℂ Act 0).comp (T.comp H))
    (fderiv ℂ (fderiv ℂ Φ) 0) hVd M (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hA')),
    fun HB hHB hHBr hHΔ hcrit ↦ ⟨by rw [map_sub, hHB, sub_self],
    (norm_sub_lt_two_mul_and_norm_add_lt_three_mul hHBr).1 A' hA', ?_⟩⟩
  exact (forall_add_half_sub_add_eq_zero_iff_sub ((fderiv ℂ Act 0).comp T) (P.bilinearComp T T)
    ((fderiv ℂ Act 0).comp (T.comp H)) (fderiv ℂ (fderiv ℂ Φ) 0) (fderiv ℂ V) G (B := A')
    (HB := HB) hHΔ).1 (key.1 hcrit)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.isCriticalConfiguration_id_iff_forall_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isCriticalConfiguration_id_iff_forall_apply_eq_zero

/-- info:
'LatticeGauge.isCriticalConfiguration_id_re_iff_forall_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isCriticalConfiguration_id_re_iff_forall_apply_eq_zero

/-- info:
'LatticeGauge.hasFDerivAt_add_half_sub_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.hasFDerivAt_add_half_sub_add

/-- info:
'LatticeGauge.isCriticalConfiguration_id_re_add_half_sub_add_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isCriticalConfiguration_id_re_add_half_sub_add_iff

/-- info:
'LatticeGauge.isCriticalConfiguration_id_iff_sub_add_constrainedGreen_add_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isCriticalConfiguration_id_iff_sub_add_constrainedGreen_add_eq_zero

/-- info:
'LatticeGauge.norm_sub_lt_two_mul_and_norm_add_lt_three_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sub_lt_two_mul_and_norm_add_lt_three_mul

/-- info:
'LatticeGauge.Multiscale.exists_isCriticalConfiguration_re_iff_covariantGrad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_isCriticalConfiguration_re_iff_covariantGrad

/-- info:
'LatticeGauge.forall_add_half_sub_add_eq_zero_iff_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.forall_add_half_sub_add_eq_zero_iff_sub

/-- info:
'LatticeGauge.isCriticalConfiguration_id_re_iff_forall_re_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isCriticalConfiguration_id_re_iff_forall_re_apply_eq_zero

/-- info:
'LatticeGauge.isCriticalConfiguration_id_re_add_half_sub_add_iff_re'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isCriticalConfiguration_id_re_add_half_sub_add_iff_re

/-- info:
'LatticeGauge.exists_isCriticalConfiguration_id_sub_add_constrainedGreen_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_isCriticalConfiguration_id_sub_add_constrainedGreen_witness

/-- info:
'LatticeGauge.isCriticalConfiguration_id_iff_constrainedGreen_add_eq_zero_of_isSymmetric'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.isCriticalConfiguration_id_iff_constrainedGreen_add_eq_zero_of_isSymmetric

/-- info:
'LatticeGauge.exists_mul_add_le_and_le_div_four_and_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_mul_add_le_and_le_div_four_and_iff

/-- info:
'LatticeGauge.exists_mul_add_le_and_le_div_four_and_le_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_mul_add_le_and_le_div_four_and_le_iff

/-- info:
'LatticeGauge.exists_isCriticalConfiguration_id_constrainedGreen_add_eq_zero_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_isCriticalConfiguration_id_constrainedGreen_add_eq_zero_witness
