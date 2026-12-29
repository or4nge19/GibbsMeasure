/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.TorusHeatKernel
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.LatticeHeatIntegral
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.HodgeGreen
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Norm

/-!
# The gradient of the Green operator of the discrete torus

On the unit torus `(ℤ/n)^ι`, `d = |ι|`, with coefficients in a finite-dimensional real normed
space, the Green operator `G₀ = hodgeGreen ℝ e 0` of the Laplacian on sites (the inverse of `Δ₀` on
the fields of mean zero, `0` on the constants) has a gradient bounded in the supremum norm by
`32 d n` (rs17 solution §51.1). Hence `L₀ = Δ₀⁻¹ d₀*` maps the curl-aware norm
`max (m ‖A‖_∞, m² ‖d₁ A‖_∞)` to `max (‖ω‖_∞, m ‖d₀ ω‖_∞)` with a constant `2 + 32 d² n / m`
(rs17 (51.2)), through the flat Hodge identity (51.4) `1 - d₀ G₀ d₀* = Mean + d₁* G₀ d₁`.

## Main statements

* `NormedSpace.mul_intervalIntegral_exp_neg_smul`: `a ∫_0^T e^{-t a} dt = 1 - e^{-T a}`;
* `LatticeResolvent.norm_latticeDerivCLM_mul_intervalIntegral_exp_le`:
  `‖D_μ ∫_0^T e^{-t Δ_h} dt‖ ≤ 2 √T`, from `‖D_μ e^{-t Δ_h}‖ ≤ t^{-1/2}`;
* `LatticeResolvent.norm_exp_neg_smul_latticeLaplacianCLM_sub_mean_le`: at the mixing time
  `T = (8 d n)²` the heat semigroup is within `1/2` of the mean;
* `CubicalCochain.norm_hodgeGreen_zero_add_sub_le_torus`: `‖D_μ G₀ f‖_∞ ≤ 32 d n ‖f‖_∞`. With
  `J = ∫_0^T e^{-tΔ} dt`, `Δ J = 1 - e^{-TΔ}`, so `G₀ = (1 - Mean) J + G₀ (e^{-TΔ} - Mean)` and
  `‖D G₀‖ ≤ 2 √T + ‖D G₀‖ / 2`: no Fourier expansion (rs17 prints `C_d = 4 + 2^d π` from one; the
  constant here is `32 d`);
* `CubicalCochain.norm_codiff_apply_le`: `d*` is at most `d` times the largest backward
  difference;
* `CubicalCochain.norm_hodgeGreen_codiff_le_torus`,
  `CubicalCochain.norm_coboundary_hodgeGreen_codiff_le_torus`:
  **rs17 (51.2)**, `‖G₀ d₀* u‖_∞ ≤ 32 d² n ‖u‖_∞` and
  `‖d₀ G₀ d₀* u‖_∞ ≤ 2 ‖u‖_∞ + 32 d² n ‖d₁ u‖_∞`;
* `CubicalCochain.hodgeGreen_map_linearMap`: the Green operator commutes with linear maps of the
  coefficients (e.g. the adjoint, so `G₀` preserves self-adjoint fields).
-/

@[expose] public section

open Finset NormedSpace MeasureTheory Set

namespace LatticeResolvent

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **At the mixing time the heat semigroup of the torus is within `1/2` of the mean**: on
`(ι → ZMod n) → E`, `d = |ι| ≥ 1`, `‖e^{-T Δ_1} - Π‖ ≤ 1/2` for `T = (8 d n)²` and the mean
`Π = ∑_z |X|⁻¹ T_z`, from `‖e^{-T Δ} - Π‖ ≤ ∑_z |K_T(z) - n^{-d}|`
(`sum_abs_torusHeatKernel_sub_inv_le`) and `2 n p_T(0) ≤ 1 / (8 d)`. -/
theorem norm_exp_neg_smul_latticeLaplacianCLM_sub_mean_le :
    ‖exp ((-(8 * Fintype.card ι * n : ℝ) ^ 2) •
        latticeLaplacianCLM E (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) 1) -
      ∑ z : ι → ZMod n, (Fintype.card (ι → ZMod n) : ℝ)⁻¹ • translateCLM z‖ ≤ 1 / 2 := by
  set Δ := latticeLaplacianCLM E (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) 1 with hΔ
  set T : ℝ := (8 * Fintype.card ι * n : ℝ) ^ 2 with hT
  set N : ℝ := (Fintype.card (ι → ZMod n) : ℝ) with hN
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hd : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hT0 : 0 < T := by positivity
  have hK : exp ((-T) • Δ) - ∑ z : ι → ZMod n, N⁻¹ • translateCLM z =
      ∑ z, (torusHeatKernel n T z - N⁻¹) • translateCLM z := by
    rw [hΔ, exp_neg_smul_latticeLaplacianCLM_eq_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [one_pow, inv_one, mul_one]
    exact (sub_smul _ _ _).symm
  have hNn : N = (n : ℝ) ^ Fintype.card ι := by
    rw [hN, Fintype.card_fun, ZMod.card, Nat.cast_pow]
  have h1 : ‖exp ((-T) • Δ) - ∑ z : ι → ZMod n, N⁻¹ • translateCLM z‖ ≤
      ∑ z : ι → ZMod n, |torusHeatKernel n T z - ((n : ℝ) ^ Fintype.card ι)⁻¹| := by
    rw [hK, ← hNn]
    refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_translateCLM_le z)
  refine h1.trans ((sum_abs_torusHeatKernel_sub_inv_le hT0.le).trans ?_)
  have hp := latticeHeatKernel_zero_le_inv_sqrt hT0
  have hp0 := latticeHeatKernel_nonneg hT0.le (0 : ℤ)
  have h4T : √(4 * T) = 16 * Fintype.card ι * n := by
    rw [hT, show (4 : ℝ) * (8 * Fintype.card ι * n) ^ 2 = (16 * Fintype.card ι * n) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [h4T] at hp
  have hx : 2 * (n : ℝ) * latticeHeatKernel T 0 ≤ 1 / (8 * (Fintype.card ι : ℝ)) := by
    calc 2 * (n : ℝ) * latticeHeatKernel T 0 ≤
          2 * (n : ℝ) * (16 * (Fintype.card ι : ℝ) * n)⁻¹ := by gcongr
      _ = 1 / (8 * (Fintype.card ι : ℝ)) := by field_simp; ring
  have hpow : (1 + 2 * n * latticeHeatKernel T 0) ^ Fintype.card ι ≤ Real.exp (1 / 8) := by
    calc (1 + 2 * n * latticeHeatKernel T 0) ^ Fintype.card ι ≤
          Real.exp (2 * n * latticeHeatKernel T 0) ^ Fintype.card ι := by
          gcongr
          linarith [Real.add_one_le_exp (2 * n * latticeHeatKernel T 0)]
      _ = Real.exp (Fintype.card ι * (2 * n * latticeHeatKernel T 0)) := by
          rw [Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 8) := by
          refine Real.exp_le_exp.2 ?_
          calc (Fintype.card ι : ℝ) * (2 * n * latticeHeatKernel T 0) ≤
              Fintype.card ι * (1 / (8 * (Fintype.card ι : ℝ))) := by gcongr
            _ = 1 / 8 := by field_simp
  have he := Real.abs_exp_sub_one_le (x := 1 / 8) (by norm_num)
  have he' := le_abs_self (Real.exp (1 / 8) - 1)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at he
  linarith

end LatticeResolvent

/-! ### The gradient of the Green operator -/

namespace CubicalCochain

open CubicalCell LatticeResolvent

variable {ι E : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The gradient of the Green operator of the torus** (rs17 §51.1): on `(ℤ/n)^ι`, `d = |ι|`, for a
site field with `‖f‖_∞ ≤ s`, `‖G₀ f (x + e_μ) - G₀ f (x)‖ ≤ 32 d n s` for `G₀ = hodgeGreen ℝ e 0`.
With `T = (8 d n)²`, `J = ∫_0^T e^{-tΔ} dt` and the mean `Π`: `Δ J = 1 - e^{-TΔ}`
(`NormedSpace.mul_intervalIntegral_exp_neg_smul`), `G₀ Δ = 1 - Π` and `G₀ Π = 0`, so
`D G₀ = D J + D G₀ (e^{-TΔ} - Π)`; `‖D J‖ ≤ 2 √T` and `‖e^{-TΔ} - Π‖ ≤ 1/2` give
`‖D G₀‖ ≤ 4 √T = 32 d n`. -/
theorem norm_hodgeGreen_zero_add_sub_le_torus (f : (ι → ZMod n) → E) {s : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ s) (x : ι → ZMod n) (μ : ι) :
    ‖hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod n)) 0 (fun c ↦ f c.site)
          (vertexEquiv (x + Pi.single μ 1)) -
        hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod n)) 0 (fun c ↦ f c.site)
          (vertexEquiv x)‖ ≤ 32 * Fintype.card ι * n * s := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : Nonempty ι := ⟨μ⟩
  set e : ι → ι → ZMod n := fun ν ↦ Pi.single ν 1 with he
  have hcl : AddSubgroup.closure (Set.range e) = ⊤ := closure_range_single_zmod fun _ ↦ n
  set V : ℝ := (Fintype.card (ι → ZMod n) : ℝ) with hV
  let G : ((ι → ZMod n) → E) →ₗ[ℝ] ((ι → ZMod n) → E) :=
    { toFun := fun g y ↦ hodgeGreen ℝ e 0 (fun c ↦ g c.site) (vertexEquiv y)
      map_add' := fun g g' ↦ funext fun y ↦
        congrFun (map_add (hodgeGreen ℝ e 0) (fun c ↦ g c.site) (fun c ↦ g' c.site)) _
      map_smul' := fun r g ↦ funext fun y ↦
        congrFun (map_smul (hodgeGreen ℝ e 0) r (fun c ↦ g c.site)) _ }
  have hG (g : (ι → ZMod n) → E) (y : ι → ZMod n) :
      G g y = hodgeGreen ℝ e 0 (fun c ↦ g c.site) (vertexEquiv y) := rfl
  set Δ := latticeLaplacianCLM E e 1 with hΔ
  set D := latticeDerivCLM E e 1 μ with hD
  set T : ℝ := (8 * Fintype.card ι * n : ℝ) ^ 2 with hT
  set J := ∫ t in (0 : ℝ)..T, exp ((-t) • Δ) with hJ
  set P := exp ((-T) • Δ) with hP
  set M : ((ι → ZMod n) → E) →L[ℝ] ((ι → ZMod n) → E) := ∑ z, V⁻¹ • translateCLM z with hM
  have hGΔ (g : (ι → ZMod n) → E) : G (Δ g) = g - fun _ ↦ V⁻¹ • ∑ z, g z := by
    funext y
    have h : (fun c : CubicalCell (ι → ZMod n) ι 0 ↦ Δ g c.site) =
        hodgeLaplacian e 0 (fun c ↦ g c.site) := funext fun c ↦ by
      rw [hΔ, latticeLaplacianCLM_apply_eq_hodgeLaplacian, vertexEquiv_site, one_pow, inv_one,
        one_smul]
      rfl
    rw [hG, h, hodgeGreen_hodgeLaplacian, Pi.sub_apply, harmonicProjection_zero_apply hcl]
    rfl
  have hGc (v : E) : G (fun _ ↦ v) = 0 := funext fun y ↦ by
    rw [hG]
    exact congrFun (hodgeGreen_zero_const hcl v) _
  have hDc (v : E) : D (fun _ ↦ v) = 0 := funext fun y ↦ by
    rw [hD, latticeDerivCLM_apply, sub_self, smul_zero]
    rfl
  have hMc (g : (ι → ZMod n) → E) : M g = fun _ ↦ V⁻¹ • ∑ z, g z := funext fun y ↦ by
    rw [hM, _root_.sum_apply, Finset.sum_apply, Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z ↦ rfl
  have hΔJ (g : (ι → ZMod n) → E) : Δ (J g) = g - P g := by
    exact congrArg (fun A : ((ι → ZMod n) → E) →L[ℝ] ((ι → ZMod n) → E) ↦ A g)
      (mul_intervalIntegral_exp_neg_smul Δ T)
  have hkey (g : (ι → ZMod n) → E) : D (G g) = D (J g) + D (G ((P - M) g)) := by
    have h1 : G g = G (Δ (J g)) + G ((P - M) g) + G (M g) := by
      rw [← map_add, ← map_add, hΔJ, _root_.sub_apply, sub_add_sub_cancel,
        sub_add_cancel]
    rw [h1, hGΔ, hMc, hGc, add_zero, map_add, map_sub, hDc, sub_zero]
  set B : ((ι → ZMod n) → E) →L[ℝ] ((ι → ZMod n) → E) :=
    D * LinearMap.toContinuousLinearMap G with hB
  have hBg (g : (ι → ZMod n) → E) : B g = D (G g) := rfl
  have hDJ : ‖D * J‖ ≤ 2 * √T :=
    norm_latticeDerivCLM_mul_intervalIntegral_exp_le e one_pos (by positivity) μ
  have hq : ‖P - M‖ ≤ 1 / 2 := norm_exp_neg_smul_latticeLaplacianCLM_sub_mean_le
  have hBle : ‖B‖ ≤ 2 * √T + ‖B‖ / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
    rw [hBg, hkey]
    have h1 : ‖D (J g)‖ ≤ ‖D * J‖ * ‖g‖ := (D * J).le_opNorm g
    have h2 : ‖D (G ((P - M) g))‖ ≤ ‖B‖ * (‖P - M‖ * ‖g‖) :=
      (B.le_opNorm _).trans (by gcongr; exact (P - M).le_opNorm g)
    calc ‖D (J g) + D (G ((P - M) g))‖ ≤ ‖D * J‖ * ‖g‖ + ‖B‖ * (‖P - M‖ * ‖g‖) :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 2 * √T * ‖g‖ + ‖B‖ * (1 / 2 * ‖g‖) := by gcongr
      _ = (2 * √T + ‖B‖ / 2) * ‖g‖ := by ring
  have hBn : ‖B‖ ≤ 32 * Fintype.card ι * n := by
    have hsq : √T = 8 * Fintype.card ι * n := Real.sqrt_sq (by positivity)
    linarith
  have hs : 0 ≤ s := (norm_nonneg _).trans (hf x)
  have hfn : ‖f‖ ≤ s := (pi_norm_le_iff_of_nonneg hs).2 hf
  have hx : B f x = hodgeGreen ℝ e 0 (fun c ↦ f c.site) (vertexEquiv (x + Pi.single μ 1)) -
      hodgeGreen ℝ e 0 (fun c ↦ f c.site) (vertexEquiv x) := by
    rw [hBg, hD, latticeDerivCLM_apply, inv_one, one_smul]
    rfl
  rw [← hx]
  exact (norm_le_pi_norm (B f) x).trans ((B.le_opNorm f).trans
    (mul_le_mul hBn hfn (norm_nonneg _) (by positivity)))

/-- The backward form of `norm_hodgeGreen_zero_add_sub_le_torus`:
`‖G₀ f (x - e_μ) - G₀ f (x)‖ ≤ 32 d n s`. -/
theorem norm_hodgeGreen_zero_sub_sub_le_torus (f : (ι → ZMod n) → E) {s : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ s) (x : ι → ZMod n) (μ : ι) :
    ‖hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod n)) 0 (fun c ↦ f c.site)
          (vertexEquiv (x - Pi.single μ 1)) -
        hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod n)) 0 (fun c ↦ f c.site)
          (vertexEquiv x)‖ ≤ 32 * Fintype.card ι * n * s := by
  have h := norm_hodgeGreen_zero_add_sub_le_torus f hf (x - Pi.single μ 1) μ
  rwa [sub_add_cancel, norm_sub_rev] at h

end CubicalCochain

namespace CubicalCochain

open CubicalCell

/-! ### The flat inverse `L₀ = Δ₀⁻¹ d₀*` of the torus (rs17 (51.2)) -/

variable {ι E : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **rs17 (51.2), value part**: on `(ℤ/n)^ι`, `d = |ι|`, for a `1`-cochain with
`‖u‖_∞ ≤ a`, `‖G₀ d₀* u‖_∞ ≤ d · 32 d n a`, through `G₀ d₀* = d₀* G₁` (`hodgeGreen_codiff`),
`G₁` acting componentwise as `G₀` (`hodgeGreen_apply_eq_hodgeGreen_zero`), and the gradient
bound `norm_hodgeGreen_zero_sub_sub_le_torus`. -/
theorem norm_hodgeGreen_codiff_le_torus (u : CubicalCell (ι → ZMod n) ι 1 → E) {a : ℝ}
    (ha : 0 ≤ a) (hu : ∀ σ, ‖u σ‖ ≤ a) (x : ι → ZMod n) :
    ‖hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod n)) 0
        (codiff (fun ν ↦ (Pi.single ν 1 : ι → ZMod n)) 0 u) (vertexEquiv x)‖ ≤
      Fintype.card ι * (32 * Fintype.card ι * n * a) := by
  rw [hodgeGreen_codiff]
  refine norm_codiff_apply_le _ (by positivity) (fun y J j _ ↦ ?_) _
  rw [hodgeGreen_apply_eq_hodgeGreen_zero u ⟨y - Pi.single j 1, J⟩,
    hodgeGreen_apply_eq_hodgeGreen_zero u ⟨y, J⟩]
  exact norm_hodgeGreen_zero_sub_sub_le_torus (fun z ↦ u ⟨z, J⟩) (fun z ↦ hu _) y j

/-- **rs17 (51.2), gradient part**: on `(ℤ/n)^ι`, `d = |ι|`, for a `1`-cochain with
`‖u‖_∞ ≤ a` and `‖d₁ u‖_∞ ≤ b`, `‖d₀ G₀ d₀* u‖_∞ ≤ 2 a + d · 32 d n b`, from the flat Hodge
identity (51.4) `u - d₀ G₀ d₀* u = Mean u + d₁* G₀ d₁ u` (`sub_coboundary_hodgeGreen_codiff`):
no order-zero Riesz transform of `u` is estimated, only the curl `d₁ u`. -/
theorem norm_coboundary_hodgeGreen_codiff_le_torus (u : CubicalCell (ι → ZMod n) ι 1 → E)
    {a b : ℝ} (hb : 0 ≤ b) (hu : ∀ σ, ‖u σ‖ ≤ a)
    (hdu : ∀ τ, ‖coboundary (fun ν ↦ (Pi.single ν 1 : ι → ZMod n)) 1 u τ‖ ≤ b)
    (σ : CubicalCell (ι → ZMod n) ι 1) :
    ‖coboundary (fun ν ↦ (Pi.single ν 1 : ι → ZMod n)) 0
        (hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod n)) 0
          (codiff (fun ν ↦ (Pi.single ν 1 : ι → ZMod n)) 0 u)) σ‖ ≤
      2 * a + Fintype.card ι * (32 * Fintype.card ι * n * b) := by
  set e : ι → ι → ZMod n := fun ν ↦ Pi.single ν 1 with he
  have hcl : AddSubgroup.closure (Set.range e) = ⊤ := closure_range_single_zmod fun _ ↦ n
  have h := sub_coboundary_hodgeGreen_codiff (K := ℝ) hcl u σ
  rw [eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 h).symm]
  have hV : (0 : ℝ) < Fintype.card (ι → ZMod n) := Nat.cast_pos.2 Fintype.card_pos
  have hmean : ‖(Fintype.card (ι → ZMod n) : ℝ)⁻¹ • ∑ x, u ⟨x, σ.dirs⟩‖ ≤ a := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hV.le)]
    calc (Fintype.card (ι → ZMod n) : ℝ)⁻¹ * ‖∑ x, u ⟨x, σ.dirs⟩‖ ≤
          (Fintype.card (ι → ZMod n) : ℝ)⁻¹ * ∑ _x : ι → ZMod n, a := by
          gcongr
          exact (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ hu _)
      _ = a := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  have hR := norm_codiff_apply_le (e := e) (k := 1) (fun τ ↦ hodgeGreen ℝ e 0
      (fun c ↦ coboundary e 1 u ⟨c.site, τ.dirs⟩) (vertexEquiv τ.site))
    (δ := 32 * Fintype.card ι * n * b) (by positivity)
    (fun y J j _ ↦ norm_hodgeGreen_zero_sub_sub_le_torus (fun z ↦ coboundary e 1 u ⟨z, J⟩)
      (fun z ↦ hdu _) y j) σ
  refine (norm_sub_le _ _).trans ?_
  have := (norm_add_le _ _).trans (add_le_add hmean hR)
  linarith [hu σ]

/-! ### Linear maps of the coefficients -/

section Map

variable {X ι K M N : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [Fintype X] [Field K]
  [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K N] {e : ι → X} {k : ℕ}

/-- **The harmonic projection commutes with linear maps of the coefficients.** -/
theorem harmonicProjection_map_linearMap (f : M →ₗ[K] N) (u : CubicalCell X ι k → M) :
    harmonicProjection K e k (fun c ↦ f (u c)) = fun c ↦ f (harmonicProjection K e k u c) := by
  refine harmonicProjection_eq_of_forall ?_ fun φ g hg ↦ ?_
  · rw [hodgeLaplacian_map_linearMap, hodgeLaplacian_harmonicProjection]
    funext c
    simp
  · simpa [map_sub] using sum_dual_sub_harmonicProjection_mul (φ ∘ₗ f) u hg

/-- **The Green operator commutes with linear maps of the coefficients**: `G (f ∘ u) = f ∘ G u`
(uniqueness, `hodgeGreen_eq_of_hodgeLaplacian_eq`). For the adjoint of a `⋆`-algebra this says
that `G` preserves self-adjoint cochains. -/
theorem hodgeGreen_map_linearMap (f : M →ₗ[K] N) (u : CubicalCell X ι k → M) :
    hodgeGreen K e k (fun c ↦ f (u c)) = fun c ↦ f (hodgeGreen K e k u c) := by
  refine hodgeGreen_eq_of_hodgeLaplacian_eq ?_ ?_
  · rw [hodgeLaplacian_map_linearMap, hodgeLaplacian_hodgeGreen, harmonicProjection_map_linearMap]
    funext c
    simp [map_sub]
  · rw [harmonicProjection_map_linearMap, harmonicProjection_hodgeGreen]
    funext c
    simp

end Map

end CubicalCochain
