/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuation
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGauge
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# Local regularity and the field domains of the straight-line block step

The field domains of MBM1 §6 (photon-domain-preservation) and NLM1 (eq:connection-domains) on
the fine torus `(ℤ/n N)^ι` of a block step of odd side `n`, in the normalisation of a fine lattice
with `n` sites per unit: a fine field `B` carries `n⁻¹` times the physical field, so the three
physical norms are `n ‖B‖`, `n ‖n ∂B‖` and the `θ`-Hölder seminorm of `n (n ∂B)` over the
displacements of sup distance at most one unit.

* **Local regularity** (`IsLocallyRegular n S θ t₁ t₂ t₃ B`): the three norms on a set `S` of
  sites are at most `t₁, t₂, t₃`, at the sites for which all the sites involved lie in `S`; the
  third is NLM1's `‖δ_α ∂B‖_∞` (sup distance `0 < d(c, c') ≤ 1`, quotient `d(c, c')^α`). It is
  monotone in `S` and the bounds, additive (`IsLocallyRegular.add`), homogeneous
  (`IsLocallyRegular.smul`), and passes from scale `L n` to scale `n` with the bounds
  `t₁ / L, t₂ / L², t₃ / L^{2 + θ}` (`IsLocallyRegular.of_mul_scale`). On a product of sets a
  Hölder bound over the `ℓ¹` displacements gives it with `#ι t₃` (`isLocallyRegular_of_sum_abs`).
* **Enlarged cubes** (`enlargedCube n N M z₀ R`): the `M`-cube of blocks containing `z₀`
  (corners on the multiples of `M`, centre `cubeCentre M z₀`) enlarged by `R` blocks; for odd `M`
  and `R = L M` it is NLM1's `□†` of side `(2L + 1) M`, for `R = 5 M` NLM1's `□^{∼5}`. It
  contains the ball of blocks of radius `R` about each block of its cube
  (`torusBlockBall_subset_enlargedCube`).
* **The gauge domain** (`IsLocallyGaugeRegular n N M R θ t₁ t₂ t₃ B`): `B = B₀ + B₁` with `B₁`
  regular everywhere and `B₀` real and, on every enlarged cube, regular after subtracting the
  gradient of a real potential: NLM1's and MBM1's `R̃_k` for odd `M` and `R = L M`, with closed
  bounds. It is invariant under real gradients (`IsLocallyGaugeRegular.add_gradient`) and stable
  under adding regular fields (`IsLocallyGaugeRegular.add_isLocallyRegular`). It is the diagonal
  case of the domain with separate global and local bounds (`IsSplitGaugeRegular`, NLM1's
  `R̃_k^-`), in which a regular field adds to the global bounds only
  (`IsSplitGaugeRegular.add_isLocallyRegular`), and the imaginary part is that of the global
  part (`IsSplitGaugeRegular.mul_abs_im_le`). A site and its neighbours lie in the ball of blocks
  about the block of the site (`mem_torusBlockBall_torusBlockIndex`,
  `add_single_mem_torusBlockBall_torusBlockIndex`).
* **The total-connection domain** (`IsLocallyGaugeBounded n N M R t B`, NLM1's `G̃_k` at
  `R = 5 M`): the same split with supremum bounds `t` only, monotone in `t` and antitone in `R`
  (`IsLocallyGaugeBounded.mono`, `IsLocallyGaugeBounded.mono_radius`); the gauge domain plus a
  field of supremum norm `c` lies in it with `t₁ + c`
  (`IsLocallyGaugeRegular.isLocallyGaugeBounded_add`).
* **Real fields of small curvature lie in the domain**
  (`exists_isLocallyGaugeRegular_lineLandauMinimizer`; MBM1 Theorem 6.1, first assertion, and
  prop:photon-curvature-local-regularity): `|curl A| ≤ p` gives `H A` in the domain with bounds
  `C p`, `C` depending on `d`, `θ`, `M`, `R` only.
* **The fluctuation fields are regular everywhere** (`exists_isLocallyRegular_weakenedFluctuation`;
  MBM1 Theorem 6.1, fluctuation bound): `𝒵(s, s') ζ` has bounds `C R^{n_P + n_R} ‖ζ‖_∞` on the
  polydiscs; hence the analytic margin: a field of the domain stays in it, with the bounds
  increased by `|τ| C R^{n_P + n_R} ‖ζ‖_∞`, after adding `τ 𝒵(s, s') ζ`
  (`exists_isLocallyGaugeRegular_add_smul_weakenedFluctuation`).

Not proved here: the passage of the domain from level `k + 1` to level `k` through the split
`H_k A^min(A') = H_{k+1} A' + ∇ ω` (`exists_lineLandauMinimizer_blockMinimizer_eq_add`), which
needs the `k`-step fine torus identified with the fine torus of the step of side `L^k` for these
predicates, and the charge-dependent bounds `t_{i,k}` of MBM1.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Regular

variable {m : ℕ}

/-- **Local regularity at scale `n`** on a set `S` of sites of `(ℤ/m)^ι`, with Hölder exponent `θ`
and bounds `t₁, t₂, t₃`: `n ‖B‖ ≤ t₁`, `n ‖n (B(· + e_α) - B)‖ ≤ t₂`, and for displacements `r` of
sup norm `‖r‖ ≤ n` (sup distance at most one unit) the `n`-scaled differences change by at most
`t₃ (‖r‖ / n)^θ` times `n⁻¹`, on the bonds with both endpoints in `S` ([RN1, RNM1.tex:352]:
"Local versions use only the indicated cells in the given region"; a bond `⟨y, μ⟩` is read when
`y, y + e_μ ∈ S`): the three norms `‖·‖₁, ‖·‖₂, ‖·‖₃ = ‖δ_α ∂ ·‖_∞` of NLM1
(eq:connection-domains) and MBM1 §6 (local versions on `S`). -/
def IsLocallyRegular (n : ℕ) (S : Set (ι → ZMod m)) (θ t₁ t₂ t₃ : ℝ)
    (B : LatticeLink (ι → ZMod m) ι → ℂ) : Prop :=
  (∀ y ∈ S, ∀ μ, y + Pi.single μ 1 ∈ S → (n : ℝ) * ‖B ⟨y, μ⟩‖ ≤ t₁) ∧
  (∀ y ∈ S, ∀ α, y + Pi.single α 1 ∈ S → ∀ μ, y + Pi.single μ 1 ∈ S →
    y + Pi.single α 1 + Pi.single μ 1 ∈ S →
    (n : ℝ) * ‖(n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)‖ ≤ t₂) ∧
  (∀ (y : ι → ZMod m) (r : ι → ℤ) (α μ : ι), ‖r‖ ≤ n → y ∈ S →
    y + Pi.single α 1 ∈ S → y + (fun σ ↦ (r σ : ZMod m)) ∈ S →
    y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1 ∈ S → y + Pi.single μ 1 ∈ S →
    y + Pi.single α 1 + Pi.single μ 1 ∈ S → y + (fun σ ↦ (r σ : ZMod m)) + Pi.single μ 1 ∈ S →
    y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1 + Pi.single μ 1 ∈ S →
    (n : ℝ) * ‖(n : ℂ) * (B ⟨y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1, μ⟩ -
        B ⟨y + fun σ ↦ (r σ : ZMod m), μ⟩) -
      (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)‖ ≤ t₃ * (‖r‖ / n) ^ θ)

variable {n : ℕ} {S S' : Set (ι → ZMod m)} {θ t₁ t₂ t₃ t₁' t₂' t₃' : ℝ}
  {B B' : LatticeLink (ι → ZMod m) ι → ℂ}

theorem IsLocallyRegular.mono (h : IsLocallyRegular n S θ t₁ t₂ t₃ B) (hS : S' ⊆ S)
    (h₁ : t₁ ≤ t₁') (h₂ : t₂ ≤ t₂') (h₃ : t₃ ≤ t₃') :
    IsLocallyRegular n S' θ t₁' t₂' t₃' B := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy μ hyμ ↦ (h1 y (hS hy) μ (hS hyμ)).trans h₁,
    fun y hy α hyα μ hyμ hyαμ ↦ (h2 y (hS hy) α (hS hyα) μ (hS hyμ) (hS hyαμ)).trans h₂,
    fun y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ ↦ (h3 y r α μ hr (hS hy) (hS hyα)
      (hS hyr) (hS hyrα) (hS hyμ) (hS hyαμ) (hS hyrμ) (hS hyrαμ)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg (div_nonneg (norm_nonneg _)
    (Nat.cast_nonneg _)) _)

theorem isLocallyRegular_zero {t₁ t₂ t₃ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (h₃ : 0 ≤ t₃) :
    IsLocallyRegular n S θ t₁ t₂ t₃ (0 : LatticeLink (ι → ZMod m) ι → ℂ) := by
  refine ⟨fun y _ μ _ ↦ ?_, fun y _ α _ μ _ _ ↦ ?_, fun y r α μ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
  · simp only [Pi.zero_apply, norm_zero, mul_zero]; exact h₁
  · simp only [Pi.zero_apply, sub_self, mul_zero, norm_zero]; exact h₂
  · simp only [Pi.zero_apply, sub_self, mul_zero, norm_zero]
    exact mul_nonneg h₃ (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) _)

/-- **Local regularity is additive.** -/
theorem IsLocallyRegular.add (h : IsLocallyRegular n S θ t₁ t₂ t₃ B)
    (h' : IsLocallyRegular n S θ t₁' t₂' t₃' B') :
    IsLocallyRegular n S θ (t₁ + t₁') (t₂ + t₂') (t₃ + t₃') (B + B') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨fun y hy μ hyμ ↦ ?_, fun y hy α hyα μ hyμ hyαμ ↦ ?_,
    fun y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ ↦ ?_⟩
  · calc (n : ℝ) * ‖(B + B') ⟨y, μ⟩‖ ≤ n * ‖B ⟨y, μ⟩‖ + n * ‖B' ⟨y, μ⟩‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hn
      _ ≤ t₁ + t₁' := add_le_add (h1 y hy μ hyμ) (h1' y hy μ hyμ)
  · have e : (n : ℂ) * ((B + B') ⟨y + Pi.single α 1, μ⟩ - (B + B') ⟨y, μ⟩) =
        (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩) +
          (n : ℂ) * (B' ⟨y + Pi.single α 1, μ⟩ - B' ⟨y, μ⟩) := by
      simp only [Pi.add_apply]; ring
    rw [e]
    set X := (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)
    set Y := (n : ℂ) * (B' ⟨y + Pi.single α 1, μ⟩ - B' ⟨y, μ⟩)
    calc (n : ℝ) * ‖X + Y‖ ≤ n * (‖X‖ + ‖Y‖) := mul_le_mul_of_nonneg_left (norm_add_le X Y) hn
      _ = n * ‖X‖ + n * ‖Y‖ := by ring
      _ ≤ t₂ + t₂' := add_le_add (h2 y hy α hyα μ hyμ hyαμ) (h2' y hy α hyα μ hyμ hyαμ)
  · set rZ : ι → ZMod m := fun σ ↦ (r σ : ZMod m)
    have e : (n : ℂ) * ((B + B') ⟨y + rZ + Pi.single α 1, μ⟩ - (B + B') ⟨y + rZ, μ⟩) -
        (n : ℂ) * ((B + B') ⟨y + Pi.single α 1, μ⟩ - (B + B') ⟨y, μ⟩) =
        ((n : ℂ) * (B ⟨y + rZ + Pi.single α 1, μ⟩ - B ⟨y + rZ, μ⟩) -
          (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)) +
        ((n : ℂ) * (B' ⟨y + rZ + Pi.single α 1, μ⟩ - B' ⟨y + rZ, μ⟩) -
          (n : ℂ) * (B' ⟨y + Pi.single α 1, μ⟩ - B' ⟨y, μ⟩)) := by
      simp only [Pi.add_apply]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hn).trans ?_
    rw [mul_add, add_mul]
    exact add_le_add (h3 y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ)
      (h3' y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ)

/-- **Local regularity is homogeneous.** -/
theorem IsLocallyRegular.smul (h : IsLocallyRegular n S θ t₁ t₂ t₃ B) (c : ℂ) :
    IsLocallyRegular n S θ (‖c‖ * t₁) (‖c‖ * t₂) (‖c‖ * t₃) (c • B) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy μ hyμ ↦ ?_, fun y hy α hyα μ hyμ hyαμ ↦ ?_,
    fun y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ ↦ ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h1 y hy μ hyμ) (norm_nonneg _)
  · have e : (n : ℂ) * ((c • B) ⟨y + Pi.single α 1, μ⟩ - (c • B) ⟨y, μ⟩) =
        c * ((n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h2 y hy α hyα μ hyμ hyαμ) (norm_nonneg _)
  · set rZ : ι → ZMod m := fun σ ↦ (r σ : ZMod m)
    have e : (n : ℂ) * ((c • B) ⟨y + rZ + Pi.single α 1, μ⟩ - (c • B) ⟨y + rZ, μ⟩) -
        (n : ℂ) * ((c • B) ⟨y + Pi.single α 1, μ⟩ - (c • B) ⟨y, μ⟩) =
        c * ((n : ℂ) * (B ⟨y + rZ + Pi.single α 1, μ⟩ - B ⟨y + rZ, μ⟩) -
          (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, norm_mul, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3 y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ)
      (norm_nonneg _)

/-- **From scale `L n` to scale `n`**: regularity at scale `L n` with bounds `t₁, t₂, t₃` gives
regularity at scale `n` with the bounds `t₁ / L`, `t₂ / L²`, `t₃ / L^{2 + θ}`. -/
theorem IsLocallyRegular.of_mul_scale {L : ℕ} (hL : 0 < L) (hn : 0 < n)
    (h : IsLocallyRegular (L * n) S θ t₁ t₂ t₃ B) :
    IsLocallyRegular n S θ (t₁ / L) (t₂ / L ^ 2) (t₃ / (L : ℝ) ^ (2 + θ)) B := by
  obtain ⟨h1, h2, h3⟩ := h
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun y hy μ hyμ ↦ ?_, fun y hy α hyα μ hyμ hyαμ ↦ ?_,
    fun y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ ↦ ?_⟩
  · have := h1 y hy μ hyμ
    push_cast at this
    rw [le_div_iff₀ hLR]
    linarith [this]
  · have := h2 y hy α hyα μ hyμ hyαμ
    simp only [norm_mul, Nat.cast_mul, Complex.norm_natCast] at this
    rw [le_div_iff₀ (by positivity), norm_mul, Complex.norm_natCast]
    calc (n : ℝ) * ((n : ℝ) * ‖B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩‖) * L ^ 2
        = (L * n) * ((L : ℝ) * n * ‖B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩‖) := by ring
      _ ≤ t₂ := this
  · set rZ : ι → ZMod m := fun σ ↦ (r σ : ZMod m)
    set ρ := ‖r‖
    have hρ : 0 ≤ ρ := norm_nonneg _
    have hr' : ρ ≤ ((L * n : ℕ) : ℝ) := by
      push_cast
      exact hr.trans (le_mul_of_one_le_left hnR.le (by exact_mod_cast hL))
    have := h3 y r α μ hr' hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ
    push_cast at this
    have e : ((L : ℂ) * n) * (B ⟨y + rZ + Pi.single α 1, μ⟩ - B ⟨y + rZ, μ⟩) -
        ((L : ℂ) * n) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩) =
        (L : ℂ) * ((n : ℂ) * (B ⟨y + rZ + Pi.single α 1, μ⟩ - B ⟨y + rZ, μ⟩) -
          (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)) := by ring
    rw [e, norm_mul, Complex.norm_natCast] at this
    have hdiv : (ρ / (L * n)) ^ θ = (ρ / n) ^ θ / (L : ℝ) ^ θ := by
      rw [show ρ / (L * n) = (ρ / n) / L by field_simp,
        Real.div_rpow (div_nonneg hρ hnR.le) hLR.le]
    rw [hdiv] at this
    have hLθ : (0 : ℝ) < (L : ℝ) ^ θ := Real.rpow_pos_of_pos hLR θ
    have hL2θ : (L : ℝ) ^ (2 + θ) = L ^ 2 * (L : ℝ) ^ θ := by
      rw [Real.rpow_add hLR, Real.rpow_two]
    rw [hL2θ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (n : ℝ) * ‖(n : ℂ) * (B ⟨y + rZ + Pi.single α 1, μ⟩ - B ⟨y + rZ, μ⟩) -
          (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)‖ * (L ^ 2 * (L : ℝ) ^ θ)
        = ((L : ℝ) * n * (L * ‖(n : ℂ) * (B ⟨y + rZ + Pi.single α 1, μ⟩ -
            B ⟨y + rZ, μ⟩) - (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)‖)) *
            (L : ℝ) ^ θ := by ring
      _ ≤ (t₃ * ((ρ / n) ^ θ / (L : ℝ) ^ θ)) * (L : ℝ) ^ θ :=
          mul_le_mul_of_nonneg_right this hLθ.le
      _ = t₃ * (ρ / n) ^ θ := by field_simp

omit [Fintype ι] [LinearOrder ι] in
theorem restrict_insert_eq [DecidableEq ι] (s : ι → ℤ) {T : Finset ι} {τ : ι} (hτ : τ ∉ T) :
    (fun σ ↦ if σ ∈ insert τ T then s σ else 0) =
      (fun σ ↦ if σ ∈ T then s σ else 0) + Pi.single τ (s τ) := by
  funext σ
  by_cases hστ : σ = τ
  · subst hστ
    simp [hτ]
  · simp [Finset.mem_insert, hστ]

/-- **From `ℓ¹` displacements to sup displacements**: on a set `S` containing every site whose
coordinates are each those of one of two of its sites (a product of sets, e.g. a ball of blocks),
a Hölder bound `t₃ (∑_σ |r_σ| / n)^θ` for the displacements of `ℓ¹` length at most `n` gives the
third norm of `IsLocallyRegular` with the bound `#ι t₃`: a displacement of sup norm at most `n` is
a chain of `#ι` coordinate displacements, each of length at most its sup norm. -/
theorem isLocallyRegular_of_sum_abs (hθ : 0 ≤ θ) (ht₃ : 0 ≤ t₃)
    (hS : ∀ y ∈ S, ∀ y' ∈ S, ∀ z : ι → ZMod m, (∀ σ, z σ = y σ ∨ z σ = y' σ) → z ∈ S)
    (h1 : ∀ y ∈ S, ∀ μ, y + Pi.single μ 1 ∈ S → (n : ℝ) * ‖B ⟨y, μ⟩‖ ≤ t₁)
    (h2 : ∀ y ∈ S, ∀ α, y + Pi.single α 1 ∈ S → ∀ μ, y + Pi.single μ 1 ∈ S →
      y + Pi.single α 1 + Pi.single μ 1 ∈ S →
      (n : ℝ) * ‖(n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)‖ ≤ t₂)
    (h3 : ∀ (y : ι → ZMod m) (r : ι → ℤ) (α μ : ι), ∑ σ, |(r σ : ℝ)| ≤ n → y ∈ S →
      y + Pi.single α 1 ∈ S → y + (fun σ ↦ (r σ : ZMod m)) ∈ S →
      y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1 ∈ S → y + Pi.single μ 1 ∈ S →
      y + Pi.single α 1 + Pi.single μ 1 ∈ S → y + (fun σ ↦ (r σ : ZMod m)) + Pi.single μ 1 ∈ S →
      y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1 + Pi.single μ 1 ∈ S →
      (n : ℝ) * ‖(n : ℂ) * (B ⟨y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1, μ⟩ -
          B ⟨y + fun σ ↦ (r σ : ZMod m), μ⟩) -
        (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)‖ ≤
        t₃ * ((∑ σ, |(r σ : ℝ)|) / n) ^ θ) :
    IsLocallyRegular n S θ t₁ t₂ (Fintype.card ι * t₃) B := by
  classical
  refine ⟨h1, h2, fun y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ ↦ ?_⟩
  set D : (ι → ZMod m) → ℂ := fun z ↦ (n : ℂ) * (B ⟨z + Pi.single α 1, μ⟩ - B ⟨z, μ⟩) with hD
  set yT : Finset ι → ι → ZMod m :=
    fun T ↦ y + fun σ ↦ (((fun σ ↦ if σ ∈ T then r σ else 0) σ : ℤ) : ZMod m) with hyT
  have hmem (T : Finset ι) : (yT T ∈ S ∧ yT T + Pi.single α 1 ∈ S) ∧
      yT T + Pi.single μ 1 ∈ S ∧ yT T + Pi.single α 1 + Pi.single μ 1 ∈ S := by
    refine ⟨⟨hS y hy _ hyr _ fun σ ↦ ?_, hS _ hyα _ hyrα _ fun σ ↦ ?_⟩,
      hS _ hyμ _ hyrμ _ fun σ ↦ ?_, hS _ hyαμ _ hyrαμ _ fun σ ↦ ?_⟩ <;>
    · by_cases hσ : σ ∈ T
      · right; simp [yT, hσ]
      · left; simp [yT, hσ]
  have hrσ (τ : ι) : |(r τ : ℝ)| ≤ ‖r‖ := by
    have := norm_le_pi_norm r τ
    rwa [Int.norm_eq_abs] at this
  have key : ∀ T : Finset ι, (n : ℝ) * ‖D (yT T) - D y‖ ≤ T.card * (t₃ * (‖r‖ / n) ^ θ) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [yT, D, ← Pi.zero_def]
    | insert τ T hτ ih =>
      have hstep : yT (insert τ T) =
          yT T + fun σ ↦ (((Pi.single τ (r τ) : ι → ℤ) σ : ℤ) : ZMod m) := by
        funext σ
        simp only [yT, Pi.add_apply]
        by_cases hστ : σ = τ
        · subst hστ
          simp [hτ]
        · simp [hστ]
      have hs : ∑ σ, |(((Pi.single τ (r τ) : ι → ℤ) σ : ℤ) : ℝ)| = |(r τ : ℝ)| := by
        rw [sum_eq_single τ (fun σ _ hσ ↦ by simp [hσ]) (by simp)]
        simp
      have hH := h3 (yT T) (Pi.single τ (r τ)) α μ (by rw [hs]; exact (hrσ τ).trans hr)
        (hmem T).1.1 (hmem T).1.2 (hstep ▸ (hmem _).1.1) (hstep ▸ (hmem _).1.2) (hmem T).2.1
        (hmem T).2.2 (hstep ▸ (hmem _).2.1) (hstep ▸ (hmem _).2.2)
      rw [hs, ← hstep] at hH
      have hmono : (|(r τ : ℝ)| / n) ^ θ ≤ (‖r‖ / n) ^ θ :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (hrσ τ)
          (Nat.cast_nonneg _)) hθ
      rw [card_insert_of_notMem hτ]
      calc (n : ℝ) * ‖D (yT (insert τ T)) - D y‖
          ≤ n * ‖D (yT (insert τ T)) - D (yT T)‖ + n * ‖D (yT T) - D y‖ := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _)
              (Nat.cast_nonneg _)
        _ ≤ t₃ * (‖r‖ / n) ^ θ + T.card * (t₃ * (‖r‖ / n) ^ θ) :=
            add_le_add (hH.trans (mul_le_mul_of_nonneg_left hmono ht₃)) ih
        _ = ((T.card + 1 : ℕ) : ℝ) * (t₃ * (‖r‖ / n) ^ θ) := by push_cast; ring
  have h := key univ
  have hU : yT univ = y + fun σ ↦ (r σ : ZMod m) := by simp [yT]
  rw [hU, card_univ] at h
  exact h.trans (le_of_eq (by ring))

end Regular

section Domain

variable {n N : ℕ} [NeZero n] [NeZero N]

omit [LinearOrder ι] [NeZero n] [NeZero N] in
/-- A site lies in every ball of blocks of nonnegative radius about its own block. -/
theorem mem_torusBlockBall_torusBlockIndex {R : ℝ} (hR : 0 ≤ R) (y : ι → ZMod (n * N)) :
    y ∈ torusBlockBall n N (torusBlockIndex n N y) R :=
  (pi_norm_le_iff_of_nonneg hR).2 fun σ ↦ by simpa using hR

omit [LinearOrder ι] in
/-- A site within one step of `y` in every coordinate lies in every ball of blocks of radius at
least `1` about the block of `y`. -/
theorem mem_torusBlockBall_torusBlockIndex_of_le_one {R : ℝ} (hR : 1 ≤ R)
    (y z : ι → ZMod (n * N)) (hz : ∀ σ, (z σ - y σ).valMinAbs.natAbs ≤ 1) :
    z ∈ torusBlockBall n N (torusBlockIndex n N y) R := by
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun σ ↦ ?_
  have h := mul_natAbs_valMinAbs_torusBlockIndex_sub_le z y σ
  have h1 := hz σ
  have hn := NeZero.pos n
  have h2 : (torusBlockIndex n N z σ - torusBlockIndex n N y σ).valMinAbs.natAbs ≤ 1 := by
    refine Nat.le_of_mul_le_mul_left ?_ hn
    rw [mul_one]
    omega
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact (by exact_mod_cast h2 : (((torusBlockIndex n N z σ -
      torusBlockIndex n N y σ).valMinAbs.natAbs : ℤ) : ℝ) ≤ 1).trans hR

omit [Fintype ι] in
/-- The coordinates of `e_α + e_β`, `α ≠ β`, are `0` or `1`. -/
theorem natAbs_valMinAbs_single_add_single_le_one {α β : ι} (hαβ : α ≠ β) (σ : ι) :
    ((Pi.single α 1 + Pi.single β 1 : ι → ZMod (n * N)) σ).valMinAbs.natAbs ≤ 1 := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  refine (min_le_left _ _).trans ?_
  rw [Pi.add_apply]
  rcases eq_or_ne σ α with rfl | hσ
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne hαβ, add_zero, ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  · rw [Pi.single_eq_of_ne hσ, zero_add]
    rcases eq_or_ne σ β with rfl | hσ'
    · rw [Pi.single_eq_same, ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
    · rw [Pi.single_eq_of_ne hσ', ZMod.val_zero]
      exact zero_le_one

/-- The neighbour `y + e_α` of a site lies in every ball of blocks of radius at least `1` about the
block of `y`. -/
theorem add_single_mem_torusBlockBall_torusBlockIndex {R : ℝ} (hR : 1 ≤ R)
    (y : ι → ZMod (n * N)) (α : ι) :
    y + Pi.single α 1 ∈ torusBlockBall n N (torusBlockIndex n N y) R := by
  refine mem_torusBlockBall_torusBlockIndex_of_le_one hR y _ fun σ ↦ ?_
  rw [Pi.add_apply, add_sub_cancel_left, ZMod.valMinAbs_natAbs_eq_min]
  refine (min_le_left _ _).trans ?_
  rcases eq_or_ne σ α with rfl | hσ
  · rw [Pi.single_eq_same, ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  · rw [Pi.single_eq_of_ne hσ, ZMod.val_zero]
    exact zero_le_one

/-- The diagonal neighbour `y + e_α + e_β`, `α ≠ β`, of a site lies in every ball of blocks of
radius at least `1` about the block of `y`. -/
theorem add_single_add_single_mem_torusBlockBall_torusBlockIndex {R : ℝ} (hR : 1 ≤ R)
    (y : ι → ZMod (n * N)) {α β : ι} (hαβ : α ≠ β) :
    y + Pi.single α 1 + Pi.single β 1 ∈ torusBlockBall n N (torusBlockIndex n N y) R := by
  refine mem_torusBlockBall_torusBlockIndex_of_le_one hR y _ fun σ ↦ ?_
  rw [add_assoc, Pi.add_apply y, add_sub_cancel_left]
  exact natAbs_valMinAbs_single_add_single_le_one hαβ σ

omit [LinearOrder ι] [NeZero n] [NeZero N] in
/-- A ball of blocks contains every site whose coordinates are each those of one of two of its
sites: membership is a condition on each coordinate. -/
theorem mem_torusBlockBall_of_forall_eq_or_eq {z₀ : ι → ZMod N} {R : ℝ}
    {y y' z : ι → ZMod (n * N)} (hy : y ∈ torusBlockBall n N z₀ R)
    (hy' : y' ∈ torusBlockBall n N z₀ R) (hz : ∀ σ, z σ = y σ ∨ z σ = y' σ) :
    z ∈ torusBlockBall n N z₀ R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hy
  refine (pi_norm_le_iff_of_nonneg hR).2 fun σ ↦ ?_
  change ‖(torusBlockIndex n N z σ - z₀ σ).valMinAbs‖ ≤ R
  rcases hz σ with h | h
  · have e : torusBlockIndex n N z σ = torusBlockIndex n N y σ := by
      simp only [torusBlockIndex, h]
    rw [e]
    exact (pi_norm_le_iff_of_nonneg hR).1 hy σ
  · have e : torusBlockIndex n N z σ = torusBlockIndex n N y' σ := by
      simp only [torusBlockIndex, h]
    rw [e]
    exact (pi_norm_le_iff_of_nonneg hR).1 hy' σ

omit [LinearOrder ι] [NeZero n] [NeZero N] in
/-- **Balls of blocks inside balls of blocks**: `B(z, R) ⊆ B(z', R')` when every coordinate of
the centres is within `c` on the torus of blocks and `c + R ≤ R'`. -/
theorem torusBlockBall_subset_torusBlockBall {z z' : ι → ZMod N} {c R R' : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ σ, |((z σ - z' σ).valMinAbs : ℝ)| ≤ c) (hR : c + R ≤ R') :
    torusBlockBall n N z R ⊆ torusBlockBall n N z' R' := by
  intro y hy
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hy
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun σ ↦ ?_
  have h1 : ‖(torusBlockIndex n N y σ - z σ).valMinAbs‖ ≤ R :=
    (pi_norm_le_iff_of_nonneg hR0).1 hy σ
  have h2 := (ZMod.natAbs_valMinAbs_add_le (torusBlockIndex n N y σ - z σ) (z σ - z' σ)).trans
    (Int.natAbs_add_le _ _)
  rw [sub_add_sub_cancel] at h2
  have h2' : (((torusBlockIndex n N y σ - z' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      (((torusBlockIndex n N y σ - z σ).valMinAbs.natAbs : ℕ) : ℝ) +
        (((z σ - z' σ).valMinAbs.natAbs : ℕ) : ℝ) := by exact_mod_cast h2
  simp only [Nat.cast_natAbs, Int.cast_abs] at h2'
  change ‖(torusBlockIndex n N y σ - z' σ).valMinAbs‖ ≤ R'
  rw [Int.norm_eq_abs] at h1 ⊢
  linarith [hc σ]

variable (M : ℕ) in
/-- **The centre block of the `M`-cube of a block**: the cubes of `M × ⋯ × M` blocks have their
corners on the multiples of `M` (the convention of `cubeIndex`), and the block `z` lies in the
cube with centre block `M ⌊z / M⌋ + ⌊(M - 1) / 2⌋`. -/
def cubeCentre (z : ι → ZMod N) : ι → ZMod N :=
  fun σ ↦ (((z σ).val / M * M + (M - 1) / 2 : ℕ) : ZMod N)

omit [Fintype ι] [LinearOrder ι] [NeZero n] in
/-- A block is within sup distance `⌊M / 2⌋` of the centre of its `M`-cube. -/
theorem abs_valMinAbs_sub_cubeCentre_le {M : ℕ} (hM : 0 < M) (z : ι → ZMod N) (σ : ι) :
    |((z σ - cubeCentre M z σ).valMinAbs : ℝ)| ≤ (M / 2 : ℕ) := by
  set a := (z σ).val
  obtain ⟨P, hP⟩ : ∃ P, a / M * M = P := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, a % M = q := ⟨_, rfl⟩
  have hmod : P + q = a := by rw [← hP, ← hq]; exact Nat.div_add_mod' a M
  have hlt : q < M := hq ▸ Nat.mod_lt _ hM
  have hdiff : z σ - cubeCentre M z σ = (((a : ℤ) - ((P + (M - 1) / 2 : ℕ) : ℤ) : ℤ) : ZMod N) := by
    simp only [cubeCentre, hP, Int.cast_sub, Int.cast_natCast, a, ZMod.natCast_zmod_val]
  have h := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hdiff.symm
  have hk : ((a : ℤ) - ((P + (M - 1) / 2 : ℕ) : ℤ)).natAbs ≤ M / 2 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    constructor <;> omega
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h.trans hk

variable (n N) in
/-- **The enlarged cube** `□†`: the `M`-cube of blocks containing the block `z₀`
(`cubeCentre`), enlarged by `R` blocks in every direction, i.e. the sites of the fine torus whose
block is within sup distance `⌊M / 2⌋ + R` of the centre block. For odd `M` it is the cube of side
`M + 2 R` concentric with the `M`-cube: for `R = L M` NLM1's and MBM1's `□†` of side `(2L + 1) M`
(NLM1 eq:connection-domains, MBM1 §curvature), for `R = 5 M` NLM1's `□^{∼5}` of side `11 M` (the
domain `G̃_k`). -/
def enlargedCube (M : ℕ) (z₀ : ι → ZMod N) (R : ℝ) : Set (ι → ZMod (n * N)) :=
  torusBlockBall n N (cubeCentre M z₀) ((M / 2 : ℕ) + R)

omit [LinearOrder ι] [NeZero n] in
/-- **An enlarged cube contains the ball of blocks of radius `R` about each block of its
`M`-cube.** -/
theorem torusBlockBall_subset_enlargedCube {M : ℕ} (hM : 0 < M) {R : ℝ} (z₀ : ι → ZMod N) :
    torusBlockBall n N z₀ R ⊆ enlargedCube n N M z₀ R :=
  torusBlockBall_subset_torusBlockBall (Nat.cast_nonneg _) (abs_valMinAbs_sub_cubeCentre_le hM z₀)
    le_rfl

omit [LinearOrder ι] [NeZero n] in
/-- A site lies in the enlarged cube of its block. -/
theorem mem_enlargedCube_torusBlockIndex {M : ℕ} (hM : 0 < M) {R : ℝ} (hR : 0 ≤ R)
    (y : ι → ZMod (n * N)) : y ∈ enlargedCube n N M (torusBlockIndex n N y) R :=
  torusBlockBall_subset_enlargedCube hM _ (mem_torusBlockBall_torusBlockIndex hR y)

/-- The neighbour `y + e_α` of a site lies in the enlarged cube of the block of `y` when the
enlargement is at least one block. -/
theorem add_single_mem_enlargedCube_torusBlockIndex {M : ℕ} (hM : 0 < M) {R : ℝ} (hR : 1 ≤ R)
    (y : ι → ZMod (n * N)) (α : ι) :
    y + Pi.single α 1 ∈ enlargedCube n N M (torusBlockIndex n N y) R :=
  torusBlockBall_subset_enlargedCube hM _ (add_single_mem_torusBlockBall_torusBlockIndex hR y α)

/-- The diagonal neighbour `y + e_α + e_β`, `α ≠ β`, of a site lies in the enlarged cube of the
block of `y` when the enlargement is at least one block. -/
theorem add_single_add_single_mem_enlargedCube_torusBlockIndex {M : ℕ} (hM : 0 < M) {R : ℝ}
    (hR : 1 ≤ R) (y : ι → ZMod (n * N)) {α β : ι} (hαβ : α ≠ β) :
    y + Pi.single α 1 + Pi.single β 1 ∈ enlargedCube n N M (torusBlockIndex n N y) R :=
  torusBlockBall_subset_enlargedCube hM _
    (add_single_add_single_mem_torusBlockBall_torusBlockIndex hR y hαβ)

omit [LinearOrder ι] [NeZero n] [NeZero N] in
/-- The enlarged cubes increase with the enlargement. -/
theorem enlargedCube_mono {M : ℕ} {R R' : ℝ} (hR : R ≤ R') (z₀ : ι → ZMod N) :
    enlargedCube n N M z₀ R ⊆ enlargedCube n N M z₀ R' := by
  intro y hy
  unfold enlargedCube torusBlockBall at hy ⊢
  simp only [Set.mem_ofPred_eq] at hy ⊢
  linarith

omit [LinearOrder ι] [NeZero n] [NeZero N] in
/-- An enlarged cube contains every site whose coordinates are each those of one of two of its
sites. -/
theorem mem_enlargedCube_of_forall_eq_or_eq {M : ℕ} {z₀ : ι → ZMod N} {R : ℝ}
    {y y' z : ι → ZMod (n * N)} (hy : y ∈ enlargedCube n N M z₀ R)
    (hy' : y' ∈ enlargedCube n N M z₀ R) (hz : ∀ σ, z σ = y σ ∨ z σ = y' σ) :
    z ∈ enlargedCube n N M z₀ R :=
  mem_torusBlockBall_of_forall_eq_or_eq hy hy' hz

variable (n N) in
/-- **The gauge domain with separate bounds**: `B = B₀ + B₁` with `B₁` regular on the whole torus
with the bounds `t₁, t₂, t₃` and `B₀` real and, on the enlarged cube of every block
(`enlargedCube n N M z₀ R`, the `M`-cube enlarged by `R` blocks), regular with the bounds
`u₁, u₂, u₃` after subtracting the gradient of a real potential. For odd `M`, `R = L M`,
`tᵢ = (1 - e^ε) θᵢ` and `uᵢ = θᵢ` it is NLM1's `R̃_k^-` (eq:connection-domains) with closed
bounds. -/
def IsSplitGaugeRegular (M : ℕ) (R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ)
    (B : LatticeLink (ι → ZMod (n * N)) ι → ℂ) : Prop :=
  ∃ B₀ B₁ : LatticeLink (ι → ZMod (n * N)) ι → ℂ, B = B₀ + B₁ ∧ (∀ l, (B₀ l).im = 0) ∧
    IsLocallyRegular n Set.univ θ t₁ t₂ t₃ B₁ ∧
    ∀ z₀ : ι → ZMod N, ∃ ν : (ι → ZMod (n * N)) → ℝ,
      IsLocallyRegular n (enlargedCube n N M z₀ R) θ u₁ u₂ u₃
        fun l ↦ B₀ l - (gradient (Pi.single · 1) ν l : ℂ)

variable (n N) in
/-- **The gauge domain**: `B = B₀ + B₁` with `B₁` regular on the whole torus and `B₀` real and,
on the enlarged cube of every block, regular after subtracting the gradient of a real potential
(MBM1 §6 and NLM1 eq:connection-domains, `R̃_k` for odd `M` and `R = L M`, closed bounds): the
split domain with equal bounds. -/
abbrev IsLocallyGaugeRegular (M : ℕ) (R θ t₁ t₂ t₃ : ℝ)
    (B : LatticeLink (ι → ZMod (n * N)) ι → ℂ) : Prop :=
  IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ t₁ t₂ t₃ B

variable {M : ℕ} {R θ t₁ t₂ t₃ t₁' t₂' t₃' u₁ u₂ u₃ u₁' u₂' u₃' : ℝ}
  {B Z : LatticeLink (ι → ZMod (n * N)) ι → ℂ}

omit [NeZero n] [NeZero N] in
/-- The split domain is monotone in the bounds. -/
theorem IsSplitGaugeRegular.mono (h : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ B)
    (ht₁ : t₁ ≤ t₁') (ht₂ : t₂ ≤ t₂') (ht₃ : t₃ ≤ t₃') (hu₁ : u₁ ≤ u₁') (hu₂ : u₂ ≤ u₂')
    (hu₃ : u₃ ≤ u₃') : IsSplitGaugeRegular n N M R θ t₁' t₂' t₃' u₁' u₂' u₃' B := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  refine ⟨B₀, B₁, hB, hre, hB₁.mono le_rfl ht₁ ht₂ ht₃, fun z₀ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := h₀ z₀
  exact ⟨ν, hν.mono le_rfl hu₁ hu₂ hu₃⟩

omit [NeZero n] [NeZero N] in
/-- **Adding a regular field to the global part**: the global bounds add up, the local real bounds
stay. -/
theorem IsSplitGaugeRegular.add_isLocallyRegular
    (h : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ B)
    (hZ : IsLocallyRegular n Set.univ θ t₁' t₂' t₃' Z) :
    IsSplitGaugeRegular n N M R θ (t₁ + t₁') (t₂ + t₂') (t₃ + t₃') u₁ u₂ u₃ (B + Z) := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  exact ⟨B₀, B₁ + Z, by rw [hB, add_assoc], hre, hB₁.add hZ, h₀⟩

omit [NeZero n] [NeZero N] in
/-- **The imaginary part on the split domain**: `n |Im B| ≤ t₁`, the real-gauge part being
real. -/
theorem IsSplitGaugeRegular.mul_abs_im_le
    (h : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ B) (l : LatticeLink (ι → ZMod (n * N)) ι) :
    (n : ℝ) * |(B l).im| ≤ t₁ := by
  obtain ⟨B₀, B₁, rfl, hre, h₁, -⟩ := h
  rw [Pi.add_apply, Complex.add_im, hre, zero_add]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (Nat.cast_nonneg _)).trans
    (h₁.1 l.site (Set.mem_univ _) l.dir (Set.mem_univ _))

omit [NeZero n] [NeZero N] in
/-- **The domain is invariant under real gauge transformations.** -/
theorem IsLocallyGaugeRegular.add_gradient (h : IsLocallyGaugeRegular n N M R θ t₁ t₂ t₃ B)
    (ω : (ι → ZMod (n * N)) → ℝ) :
    IsLocallyGaugeRegular n N M R θ t₁ t₂ t₃
      (B + fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) := by
  obtain ⟨B₀, B₁, hB, hre, h₁, h₀⟩ := h
  refine ⟨B₀ + fun l ↦ (gradient (Pi.single · 1) ω l : ℂ), B₁, ?_, fun l ↦ ?_, h₁,
    fun z₀ ↦ ?_⟩
  · rw [hB]; abel
  · simp [hre l]
  · obtain ⟨ν, hν⟩ := h₀ z₀
    refine ⟨ν + ω, ?_⟩
    have e : (fun l ↦ (B₀ + fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) l -
        (gradient (Pi.single · 1) (ν + ω) l : ℂ)) =
        fun l ↦ B₀ l - (gradient (Pi.single · 1) ν l : ℂ) := by
      funext l
      simp only [Pi.add_apply, map_add]
      push_cast
      ring
    rw [e]
    exact hν

omit [NeZero n] [NeZero N] in
/-- **Adding a regular field keeps a field in the domain**, with the bounds added. -/
theorem IsLocallyGaugeRegular.add_isLocallyRegular (h : IsLocallyGaugeRegular n N M R θ t₁ t₂ t₃ B)
    (hZ : IsLocallyRegular n Set.univ θ t₁' t₂' t₃' Z) (h₁ : 0 ≤ t₁') (h₂ : 0 ≤ t₂')
    (h₃ : 0 ≤ t₃') :
    IsLocallyGaugeRegular n N M R θ (t₁ + t₁') (t₂ + t₂') (t₃ + t₃') (B + Z) :=
  (IsSplitGaugeRegular.add_isLocallyRegular h hZ).mono le_rfl le_rfl le_rfl
    (le_add_of_nonneg_right h₁) (le_add_of_nonneg_right h₂) (le_add_of_nonneg_right h₃)

variable (n N) in
/-- **The total-connection domain with supremum bounds** (NLM1's `G̃_k` for odd `M` and `R = 5 M`,
the enlarged cubes `□^{∼5}` of side `11 M`; closed bounds): `B = B₀ + B₁` with `n ‖B₁‖ ≤ t` on the
whole torus and `B₀` real with, on the bonds of the enlarged cube of every block (both endpoints
in it, NLM1.tex:508), a real-gauge representative of supremum norm at most `t`. -/
def IsLocallyGaugeBounded (M : ℕ) (R t : ℝ) (B : LatticeLink (ι → ZMod (n * N)) ι → ℂ) : Prop :=
  ∃ B₀ B₁ : LatticeLink (ι → ZMod (n * N)) ι → ℂ, B = B₀ + B₁ ∧ (∀ l, (B₀ l).im = 0) ∧
    (∀ l, (n : ℝ) * ‖B₁ l‖ ≤ t) ∧
    ∀ z₀ : ι → ZMod N, ∃ ν : (ι → ZMod (n * N)) → ℝ, ∀ y ∈ enlargedCube n N M z₀ R, ∀ μ,
      y + Pi.single μ 1 ∈ enlargedCube n N M z₀ R →
      (n : ℝ) * ‖B₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) ν ⟨y, μ⟩ : ℂ)‖ ≤ t

omit [NeZero n] [NeZero N] in
/-- The total-connection domain is monotone in its bound. -/
theorem IsLocallyGaugeBounded.mono {t t' : ℝ} (h : IsLocallyGaugeBounded n N M R t B)
    (ht : t ≤ t') : IsLocallyGaugeBounded n N M R t' B := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  refine ⟨B₀, B₁, hB, hre, fun l ↦ (hB₁ l).trans ht, fun z₀ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := h₀ z₀
  exact ⟨ν, fun y hy μ hyμ ↦ (hν y hy μ hyμ).trans ht⟩

omit [NeZero n] [NeZero N] in
/-- The total-connection domain is antitone in the enlargement of the cubes. -/
theorem IsLocallyGaugeBounded.mono_radius {t R' : ℝ} (h : IsLocallyGaugeBounded n N M R t B)
    (hR : R' ≤ R) : IsLocallyGaugeBounded n N M R' t B := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  refine ⟨B₀, B₁, hB, hre, hB₁, fun z₀ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := h₀ z₀
  exact ⟨ν, fun y hy μ hyμ ↦ hν y (enlargedCube_mono hR z₀ hy) μ (enlargedCube_mono hR z₀ hyμ)⟩

omit [NeZero n] [NeZero N] in
/-- **The gauge domain plus a bounded field is in the total-connection domain**
([NL1, eq:rg-total-domain-inclusion]): `n ‖B₁ + C‖ ≤ t₁ + c` and the local real parts keep the
bound `t₁ ≤ t₁ + c`. -/
theorem IsLocallyGaugeRegular.isLocallyGaugeBounded_add
    (h : IsLocallyGaugeRegular n N M R θ t₁ t₂ t₃ B) {C : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hC : ∀ l, (n : ℝ) * ‖C l‖ ≤ c) :
    IsLocallyGaugeBounded n N M R (t₁ + c) (B + C) := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  refine ⟨B₀, B₁ + C, by rw [hB, add_assoc], hre, fun l ↦ ?_, fun z₀ ↦ ?_⟩
  · calc (n : ℝ) * ‖(B₁ + C) l‖ ≤ n * ‖B₁ l‖ + n * ‖C l‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg _)
      _ ≤ t₁ + c := add_le_add (hB₁.1 l.site (Set.mem_univ _) l.dir (Set.mem_univ _)) (hC l)
  · obtain ⟨ν, hν⟩ := h₀ z₀
    exact ⟨ν, fun y hy μ hyμ ↦ (hν.1 y hy μ hyμ).trans (le_add_of_nonneg_right hc)⟩

end Domain

section Membership

/-- **Real fields of small curvature lie in the domain** (MBM1 Theorem 6.1, first assertion, and
MBM1 prop:photon-curvature-local-regularity): for `0 ≤ θ < 1`, a cube side `M` and an enlargement
`R` there is `C` such that for every odd `n`, every `N ≥ 2 (⌊M / 2⌋ + R + 1)` and every real coarse
field with `|curl A| ≤ p`, the fine field `H A` lies in the gauge domain with the bounds `C p`. -/
theorem exists_isLocallyGaugeRegular_lineLandauMinimizer {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (M : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n → 2 * ((M / 2 : ℕ) + R + 1) ≤ N →
      ∀ (A : LatticeLink (ι → ZMod N) ι → ℝ) (p : ℝ), 0 ≤ p →
        (∀ P, |curl (Pi.single · 1) A P| ≤ p) →
        IsLocallyGaugeRegular n N M R θ (C * p) (C * p) (C * p)
          fun l ↦ (lineLandauMinimizer n N 1 A l : ℂ) := by
  obtain ⟨C, hC⟩ := exists_localGauge_lineLandauMinimizer ι hθ0 hθ1 ((M / 2 : ℕ) + R)
  refine ⟨(Fintype.card ι + 1) * max C 0, fun n N _ _ hn hR A p hp hA ↦ ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hC0 : 0 ≤ max C 0 * p := mul_nonneg (le_max_right _ _) hp
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hCp : 0 ≤ (Fintype.card ι + 1) * max C 0 * p := by rw [mul_assoc]; positivity
  have hle : max C 0 * p ≤ (Fintype.card ι + 1) * max C 0 * p := by
    rw [mul_assoc]; exact le_mul_of_one_le_left hC0 (by linarith)
  have hle' : (Fintype.card ι : ℝ) * (max C 0 * p) ≤ (Fintype.card ι + 1) * max C 0 * p := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hC0
  refine ⟨fun l ↦ (lineLandauMinimizer n N 1 A l : ℂ), 0, by rw [add_zero], fun l ↦ by simp,
    isLocallyRegular_zero hCp hCp hCp, fun z₀ ↦ ?_⟩
  obtain ⟨G, ⟨ν, hGν⟩, h0, h1, h2⟩ := hC n N hn hR A (cubeCentre M z₀) p hp hA
  have hfield : (fun l : LatticeLink (ι → ZMod (n * N)) ι ↦ (lineLandauMinimizer n N 1 A l : ℂ) -
      (gradient (Pi.single · 1) ν l : ℂ)) = fun l ↦ (G l : ℂ) := by
    funext l
    have hl : (lineLandauMinimizer n N 1 A l : ℂ) =
        ((G l + gradient (Pi.single · 1) ν l : ℝ) : ℂ) := by
      rw [eq_sub_iff_add_eq.1 (hGν l)]
    rw [hl]
    push_cast
    ring
  refine ⟨ν, ?_⟩
  beta_reduce
  rw [hfield]
  refine (isLocallyRegular_of_sum_abs hθ0 hC0
    (fun y hy y' hy' z hz ↦ mem_enlargedCube_of_forall_eq_or_eq hy hy' hz)
    (fun y hy μ _ ↦ ?_) (fun y hy α hyα μ _ _ ↦ ?_)
    (fun y r α μ hr hy hyα hyr hyrα _ _ _ _ ↦ ?_)).mono subset_rfl hle hle hle'
  · rw [Complex.norm_real, Real.norm_eq_abs]
    calc (n : ℝ) * |G ⟨y, μ⟩| ≤ n * (C * (n : ℝ)⁻¹ * p) :=
          mul_le_mul_of_nonneg_left (h0 y hy μ) hnR.le
      _ = C * p := by field_simp
      _ ≤ max C 0 * p := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
  · have e : (n : ℂ) * ((G ⟨y + Pi.single α 1, μ⟩ : ℂ) - (G ⟨y, μ⟩ : ℂ)) =
        (((n : ℝ) * (G ⟨y + Pi.single α 1, μ⟩ - G ⟨y, μ⟩) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    calc (n : ℝ) * |(n : ℝ) * (G ⟨y + Pi.single α 1, μ⟩ - G ⟨y, μ⟩)|
        ≤ n * (C * (n : ℝ)⁻¹ * p) := mul_le_mul_of_nonneg_left (h1 y hy α hyα μ) hnR.le
      _ = C * p := by field_simp
      _ ≤ max C 0 * p := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
  · set rZ : ι → ZMod (n * N) := fun σ ↦ (r σ : ZMod (n * N))
    have e : (n : ℂ) * ((G ⟨y + rZ + Pi.single α 1, μ⟩ : ℂ) - (G ⟨y + rZ, μ⟩ : ℂ)) -
        (n : ℂ) * ((G ⟨y + Pi.single α 1, μ⟩ : ℂ) - (G ⟨y, μ⟩ : ℂ)) =
        (((n : ℝ) * (G ⟨y + rZ + Pi.single α 1, μ⟩ - G ⟨y + rZ, μ⟩) -
          (n : ℝ) * (G ⟨y + Pi.single α 1, μ⟩ - G ⟨y, μ⟩) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have hρ : 0 ≤ ((∑ σ, |(r σ : ℝ)|) / n) ^ θ := by positivity
    calc (n : ℝ) * |(n : ℝ) * (G ⟨y + rZ + Pi.single α 1, μ⟩ - G ⟨y + rZ, μ⟩) -
          (n : ℝ) * (G ⟨y + Pi.single α 1, μ⟩ - G ⟨y, μ⟩)|
        ≤ n * (C * (n : ℝ)⁻¹ * ((∑ σ, |(r σ : ℝ)|) / n) ^ θ * p) :=
          mul_le_mul_of_nonneg_left (h2 y r α μ hr hy hyα hyr hyrα) hnR.le
      _ = C * p * ((∑ σ, |(r σ : ℝ)|) / n) ^ θ := by field_simp
      _ ≤ max C 0 * p * ((∑ σ, |(r σ : ℝ)|) / n) ^ θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hp) hρ

/-- **The weakened fluctuation fields are regular everywhere** (MBM1 Theorem 6.1, fluctuation
bound): on the polydiscs, `𝒵(s, s') ζ` is regular at scale `n` on the whole torus with the bounds
`C R^{n_P + n_R} ‖ζ‖_∞`, uniformly in the fine side, the level and the torus. -/
theorem exists_isLocallyRegular_weakenedFluctuation (L : ℕ) [NeZero L] (hL : Odd L) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (n N M K M' K' k : ℕ) [NeZero n] [NeZero N] [NeZero K]
      [NeZero K'], M * K = L * N → 9 ≤ n * M → 2 ≤ K → M' * K' = N → 2 ≤ M' →
      ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      rootParamCount ι * Real.log R ≤ γ / 2 * (L * M') →
      ∀ (s : (ι → ZMod K) → ℂ) (s' : (ι → ZMod K') → ℂ), (∀ a, ‖s a‖ ≤ R) →
      (∀ a, ‖s' a‖ ≤ R) →
      ∀ (ζ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℂ) (V : ℝ), 0 ≤ V → (∀ Υ, ‖ζ Υ‖ ≤ V) →
        IsLocallyRegular n Set.univ θ (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V)
          (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V)
          (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V)
          (weakenedFluctuation n L M K M' K' k b s s' *ᵥ ζ) := by
  obtain ⟨C, γ, hC, hγ, h⟩ := exists_norm_weakenedFluctuation_mulVec_le (ι := ι) L hL hθ0 hθ1 b
  refine ⟨(Fintype.card ι + 1) * C, γ, by positivity, hγ, fun n N M K M' K' k _ _ _ _ hN h9
    hK hN' hM' R hR hRγ hRγ' s s' hs hs' ζ V hV hζ ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := h n N M K M' K' k hN h9 hK hN' hM' R hR hRγ hRγ' s s' hs hs' ζ V hV
    hζ
  have hR0 : (0 : ℝ) ≤ R := by linarith
  set X := C * R ^ (minimizerParamCount ι + rootParamCount ι) * V with hXdef
  have hX : 0 ≤ X := by positivity
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have e : (Fintype.card ι + 1) * C * R ^ (minimizerParamCount ι + rootParamCount ι) * V =
      (Fintype.card ι + 1) * X := by rw [hXdef]; ring
  rw [e]
  refine (isLocallyRegular_of_sum_abs (S := Set.univ) hθ0 hX
    (fun _ _ _ _ _ _ ↦ Set.mem_univ _) (fun y _ μ _ ↦ ?_) (fun y _ α _ μ _ _ ↦ ?_)
    (fun y r α μ hr _ _ _ _ _ _ _ _ ↦ ?_)).mono subset_rfl (le_mul_of_one_le_left hX (by linarith))
    (le_mul_of_one_le_left hX (by linarith)) (mul_le_mul_of_nonneg_right (by linarith) hX)
  · have := h0 ⟨y, μ⟩
    rwa [norm_mul, Complex.norm_natCast] at this
  · have := h1 y μ α
    rwa [norm_mul, Complex.norm_natCast] at this
  · have := h2 y r hr μ α
    rw [norm_mul, Complex.norm_natCast] at this
    refine this.trans (le_of_eq ?_)
    ring

/-- **The analytic margin** (MBM1 Theorem 6.1, last assertion): a field of the gauge domain stays
in it after adding `τ 𝒵(s, s') ζ`, with the bounds increased by `|τ| C R^{n_P + n_R} ‖ζ‖_∞`. -/
theorem exists_isLocallyGaugeRegular_add_smul_weakenedFluctuation (L : ℕ) [NeZero L]
    (hL : Odd L) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (n N M K M' K' k : ℕ) [NeZero n] [NeZero N] [NeZero K]
      [NeZero K'], M * K = L * N → 9 ≤ n * M → 2 ≤ K → M' * K' = N → 2 ≤ M' →
      ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      rootParamCount ι * Real.log R ≤ γ / 2 * (L * M') →
      ∀ (s : (ι → ZMod K) → ℂ) (s' : (ι → ZMod K') → ℂ), (∀ a, ‖s a‖ ≤ R) →
      (∀ a, ‖s' a‖ ≤ R) →
      ∀ (ζ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℂ) (V : ℝ), 0 ≤ V → (∀ Υ, ‖ζ Υ‖ ≤ V) →
      ∀ (Mc : ℕ) (ρ t₁ t₂ t₃ : ℝ) (B : LatticeLink (ι → ZMod (n * (L * N))) ι → ℂ),
        IsLocallyGaugeRegular n (L * N) Mc ρ θ t₁ t₂ t₃ B → ∀ τ : ℂ,
        IsLocallyGaugeRegular n (L * N) Mc ρ θ
          (t₁ + ‖τ‖ * (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V))
          (t₂ + ‖τ‖ * (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V))
          (t₃ + ‖τ‖ * (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V))
          (B + τ • (weakenedFluctuation n L M K M' K' k b s s' *ᵥ ζ)) := by
  obtain ⟨C, γ, hC, hγ, h⟩ := exists_isLocallyRegular_weakenedFluctuation (ι := ι) L hL hθ0 hθ1 b
  refine ⟨C, γ, hC, hγ, fun n N M K M' K' k _ _ _ _ hN h9 hK hN' hM' R hR hRγ hRγ' s s'
    hs hs' ζ V hV hζ Mc ρ t₁ t₂ t₃ B hB τ ↦ ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hT : 0 ≤ ‖τ‖ * (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V) := by
    positivity
  exact hB.add_isLocallyRegular
    ((h n N M K M' K' k hN h9 hK hN' hM' R hR hRγ hRγ' s s' hs hs' ζ V hV hζ).smul τ)
    hT hT hT

end Membership

end LatticeGauge.Abelian
