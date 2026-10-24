/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The two-sided scale-normalized Schur norm of measured kernels

Kernels `T : Matrix I J 𝕜` between measured index sets act by `(T f)(x) = ∑_z μ_J(z) T(x,z) f(z)`,
so the product of `S : I → J` and `T : J → K` is `S * diagonal μ_J * T`. Each index set carries
a forward normalizer `W` and the normalizer `W⋆` of its paired object (the scales of a value and of
the force it pairs with differ: in `d = 4`, `s A` pairs with `s³ f`), and positions in a common
pseudometric space. The **forward line** of `T` at `x` is
`∑_z μ_J(z) e^{ρ d(x,z)} |W_I(x)| ‖T(x,z)‖ |W_J(z)|⁻¹` (`Matrix.kernelRowWeight`); `T` is
**two-sided bounded** by `c` if its forward lines and the forward lines of its transpose for the
paired normalizers are at most `c` (`Matrix.IsKernelBounded`). Then:

* `Matrix.kernelRowWeight_mul_diagonal_mul_le`, `Matrix.IsKernelBounded.mul`: the norm is
  submultiplicative (RS6 Lemma 2 (3.5), first part): the triangle inequality
  `d(x,w) ≤ d(x,z) + d(z,w)` and the telescoping of the normalizers;
* `Matrix.IsKernelBounded.transpose`: transposition exchanges the two lines without identifying
  the scale diagonals (RS6 (3.5), second part);
* `Matrix.norm_apply_le_of_kernelRowWeight_le`: extraction of one entry,
  `|W_I(x)| ‖T(x,z)‖ |W_J(z)|⁻¹ ≤ c μ_J(z)⁻¹ e^{-ρ d(x,z)}` (RS6 (3.7)).

This is the depth-free kernel calculus of the research note RS6 §3.1 (the depth-free
differentiated response kernel, [CA] HT-D / CMP 102b (189)); the norm is two-sided because a
one-sided bound does not control the transposes of CMP 102b (88)–(90).

## References

* T. Bałaban, CMP 102 (1985), 277, (88)–(90), (189).
-/

@[expose] public section

open Finset Real

namespace Matrix

variable {I J K P 𝕜 : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
  [PseudoMetricSpace P] [RCLike 𝕜]

/-- **The forward line of a measured kernel** at `x`:
`∑_z μ_J(z) e^{ρ d(x,z)} |W_I(x)| ‖T(x,z)‖ |W_J(z)|⁻¹`. -/
noncomputable def kernelRowWeight (ρ : ℝ) (μ : J → ℝ) (WI : I → ℝ) (WJ : J → ℝ) (pI : I → P)
    (pJ : J → P) (T : Matrix I J 𝕜) (x : I) : ℝ :=
  ∑ z, μ z * exp (ρ * dist (pI x) (pJ z)) * (|WI x| * ‖T x z‖ * |WJ z|⁻¹)

omit [Fintype I] in
/-- **Submultiplicativity of the forward lines** (RS6 (3.5)): if the forward lines of `S` are at
most `c₁` and those of `T` at most `c₂`, those of the measured product `S * diagonal μ_J * T`
are at most `c₁ c₂`. -/
theorem kernelRowWeight_mul_diagonal_mul_le {ρ : ℝ} (hρ : 0 ≤ ρ) {μJ : J → ℝ} {μK : K → ℝ}
    (hμJ : ∀ z, 0 ≤ μJ z) (hμK : ∀ w, 0 ≤ μK w) {WI : I → ℝ} {WJ : J → ℝ} {WK : K → ℝ}
    (hWJ : ∀ z, WJ z ≠ 0) {pI : I → P} {pJ : J → P} {pK : K → P} {S : Matrix I J 𝕜}
    {T : Matrix J K 𝕜} {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hS : ∀ x, kernelRowWeight ρ μJ WI WJ pI pJ S x ≤ c₁)
    (hT : ∀ z, kernelRowWeight ρ μK WJ WK pJ pK T z ≤ c₂) (x : I) :
    kernelRowWeight ρ μK WI WK pI pK (S * diagonal (fun z ↦ (μJ z : 𝕜)) * T) x ≤ c₁ * c₂ := by
  -- the normalized forward kernels
  set s : J → ℝ := fun z ↦ exp (ρ * dist (pI x) (pJ z)) * (|WI x| * ‖S x z‖ * |WJ z|⁻¹)
  set t : J → K → ℝ := fun z w ↦ exp (ρ * dist (pJ z) (pK w)) * (|WJ z| * ‖T z w‖ * |WK w|⁻¹)
  have hs0 (z : J) : 0 ≤ s z := by simp only [s]; positivity
  have hentry (w : K) : exp (ρ * dist (pI x) (pK w)) *
      (|WI x| * ‖(S * diagonal (fun z ↦ (μJ z : 𝕜)) * T) x w‖ * |WK w|⁻¹) ≤
      ∑ z, μJ z * (s z * t z w) := by
    have hn : ‖(S * diagonal (fun z ↦ (μJ z : 𝕜)) * T) x w‖ ≤ ∑ z, μJ z * (‖S x z‖ * ‖T z w‖) := by
      rw [mul_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
      rw [mul_diagonal, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hμJ z)]
      exact le_of_eq (by ring)
    have hexp (z : J) : exp (ρ * dist (pI x) (pK w)) ≤
        exp (ρ * dist (pI x) (pJ z)) * exp (ρ * dist (pJ z) (pK w)) := by
      rw [← exp_add, ← mul_add]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hρ)
    have hW (z : J) : |WI x| * |WK w|⁻¹ = (|WI x| * |WJ z|⁻¹) * (|WJ z| * |WK w|⁻¹) := by
      have : |WJ z| ≠ 0 := abs_ne_zero.2 (hWJ z)
      field_simp
    calc exp (ρ * dist (pI x) (pK w)) *
          (|WI x| * ‖(S * diagonal (fun z ↦ (μJ z : 𝕜)) * T) x w‖ * |WK w|⁻¹)
        ≤ exp (ρ * dist (pI x) (pK w)) *
            (|WI x| * (∑ z, μJ z * (‖S x z‖ * ‖T z w‖)) * |WK w|⁻¹) := by gcongr
      _ = ∑ z, μJ z * (exp (ρ * dist (pI x) (pK w)) * ((|WI x| * |WK w|⁻¹) *
            (‖S x z‖ * ‖T z w‖))) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ ↦ by ring
      _ ≤ ∑ z, μJ z * (s z * t z w) := by
          refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (hμJ z)
          rw [hW z]
          calc exp (ρ * dist (pI x) (pK w)) * (|WI x| * |WJ z|⁻¹ * (|WJ z| * |WK w|⁻¹) *
                (‖S x z‖ * ‖T z w‖))
              ≤ exp (ρ * dist (pI x) (pJ z)) * exp (ρ * dist (pJ z) (pK w)) *
                (|WI x| * |WJ z|⁻¹ * (|WJ z| * |WK w|⁻¹) * (‖S x z‖ * ‖T z w‖)) := by
                gcongr
                exact hexp z
            _ = s z * t z w := by simp only [s, t]; ring
  calc kernelRowWeight ρ μK WI WK pI pK (S * diagonal (fun z ↦ (μJ z : 𝕜)) * T) x
      ≤ ∑ w, μK w * ∑ z, μJ z * (s z * t z w) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hentry w) (hμK w)
    _ = ∑ z, μJ z * s z * ∑ w, μK w * t z w := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
    _ ≤ ∑ z, μJ z * s z * c₂ := by
        refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (hμJ z) (hs0 z))
        have := hT z
        simp only [kernelRowWeight] at this
        refine le_trans (le_of_eq ?_) this
        exact Finset.sum_congr rfl fun w _ ↦ by simp only [t]; ring
    _ = (∑ z, μJ z * s z) * c₂ := by rw [Finset.sum_mul]
    _ ≤ c₁ * c₂ := by
        refine mul_le_mul_of_nonneg_right ?_ hc₂
        have := hS x
        simp only [kernelRowWeight] at this
        refine le_trans (le_of_eq ?_) this
        exact Finset.sum_congr rfl fun z _ ↦ by simp only [s]; ring

/-- **A two-sided bounded measured kernel** (RS6 (3.4)): the forward lines of `T` with the
forward normalizers `W_I`, `W_J`, and the forward lines of its transpose with the paired
normalizers `W_J⋆`, `W_I⋆`, are at most `c`. -/
def IsKernelBounded (ρ : ℝ) (μI : I → ℝ) (μJ : J → ℝ) (WI WIs : I → ℝ) (WJ WJs : J → ℝ)
    (pI : I → P) (pJ : J → P) (T : Matrix I J 𝕜) (c : ℝ) : Prop :=
  (∀ x, kernelRowWeight ρ μJ WI WJ pI pJ T x ≤ c) ∧
    ∀ z, kernelRowWeight ρ μI WJs WIs pJ pI Tᵀ z ≤ c

omit [DecidableEq J] in
/-- **Transposition exchanges the two lines** (RS6 (3.5)). -/
theorem IsKernelBounded.transpose {ρ : ℝ} {μI : I → ℝ} {μJ : J → ℝ} {WI WIs : I → ℝ}
    {WJ WJs : J → ℝ} {pI : I → P} {pJ : J → P} {T : Matrix I J 𝕜} {c : ℝ}
    (h : IsKernelBounded ρ μI μJ WI WIs WJ WJs pI pJ T c) :
    IsKernelBounded ρ μJ μI WJs WJ WIs WI pJ pI Tᵀ c :=
  ⟨h.2, by simpa only [transpose_transpose] using h.1⟩

/-- **Submultiplicativity of the two-sided norm** (RS6 Lemma 2 (3.5)). -/
theorem IsKernelBounded.mul {ρ : ℝ} (hρ : 0 ≤ ρ) {μI : I → ℝ} {μJ : J → ℝ} {μK : K → ℝ}
    (hμI : ∀ x, 0 ≤ μI x) (hμJ : ∀ z, 0 ≤ μJ z) (hμK : ∀ w, 0 ≤ μK w) {WI WIs : I → ℝ}
    {WJ WJs : J → ℝ} {WK WKs : K → ℝ} (hWJ : ∀ z, WJ z ≠ 0) (hWJs : ∀ z, WJs z ≠ 0)
    {pI : I → P} {pJ : J → P} {pK : K → P} {S : Matrix I J 𝕜} {T : Matrix J K 𝕜}
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hS : IsKernelBounded ρ μI μJ WI WIs WJ WJs pI pJ S c₁)
    (hT : IsKernelBounded ρ μJ μK WJ WJs WK WKs pJ pK T c₂) :
    IsKernelBounded ρ μI μK WI WIs WK WKs pI pK (S * diagonal (fun z ↦ (μJ z : 𝕜)) * T)
      (c₁ * c₂) := by
  refine ⟨kernelRowWeight_mul_diagonal_mul_le hρ hμJ hμK hWJ hc₂ hS.1 hT.1, fun w ↦ ?_⟩
  have e : (S * diagonal (fun z ↦ (μJ z : 𝕜)) * T)ᵀ =
      Tᵀ * diagonal (fun z ↦ (μJ z : 𝕜)) * Sᵀ := by
    rw [transpose_mul, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  rw [e, mul_comm c₁]
  exact kernelRowWeight_mul_diagonal_mul_le hρ hμJ hμI hWJs hc₁ hT.2 hS.2 w

omit [Fintype I] [DecidableEq J] in
/-- **Extraction of one entry** (RS6 (3.7)): a kernel with forward lines at most `c` has
`|W_I(x)| ‖T(x,z)‖ |W_J(z)|⁻¹ ≤ c μ_J(z)⁻¹ e^{-ρ d(x,z)}` wherever `μ_J(z) > 0`. -/
theorem norm_apply_le_of_kernelRowWeight_le {ρ : ℝ} {μ : J → ℝ} (hμ : ∀ z, 0 ≤ μ z)
    {WI : I → ℝ} {WJ : J → ℝ} {pI : I → P} {pJ : J → P} {T : Matrix I J 𝕜} {c : ℝ} {x : I}
    (h : kernelRowWeight ρ μ WI WJ pI pJ T x ≤ c) {z : J} (hz : 0 < μ z) :
    |WI x| * ‖T x z‖ * |WJ z|⁻¹ ≤ c * (μ z)⁻¹ * exp (-(ρ * dist (pI x) (pJ z))) := by
  have hle : μ z * exp (ρ * dist (pI x) (pJ z)) * (|WI x| * ‖T x z‖ * |WJ z|⁻¹) ≤ c :=
    (Finset.single_le_sum (f := fun z ↦ μ z * exp (ρ * dist (pI x) (pJ z)) *
      (|WI x| * ‖T x z‖ * |WJ z|⁻¹)) (fun z _ ↦ by have := hμ z; positivity)
      (Finset.mem_univ z)).trans h
  have hpos : 0 < μ z * exp (ρ * dist (pI x) (pJ z)) := mul_pos hz (exp_pos _)
  rw [← le_div_iff₀' hpos] at hle
  refine hle.trans_eq ?_
  rw [exp_neg]
  field_simp

end Matrix
