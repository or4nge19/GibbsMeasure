/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuation
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGauge

/-!
# Local regularity and the field domains of the straight-line block step

The field domains of MBM1 §6 (photon-domain-preservation) on the fine torus `(ℤ/n N)^ι` of a
block step of odd side `n`, in the normalisation of a fine lattice with `n` sites per unit: a fine
field `B` carries `n⁻¹` times the physical field, so the three physical norms are `n ‖B‖`,
`n ‖n ∂B‖` and the `θ`-Hölder seminorm of `n (n ∂B)` over displacements of at most one unit.

* **Local regularity** (`IsLocallyRegular n S θ t₁ t₂ t₃ B`): the three norms on a set `S` of
  sites are at most `t₁, t₂, t₃`, at the sites for which all the sites involved lie in `S`. It is
  monotone in `S` and the bounds, additive (`IsLocallyRegular.add`), homogeneous
  (`IsLocallyRegular.smul`), and passes from scale `L n` to scale `n` with the bounds
  `t₁ / L, t₂ / L², t₃ / L^{2 + θ}` (`IsLocallyRegular.of_mul_scale`).
* **The gauge domain** (`IsLocallyGaugeRegular n N R θ t₁ t₂ t₃ B`): `B = B₀ + B₁` with `B₁`
  regular everywhere and `B₀` real and, on the ball of blocks of radius `R` about every coarse
  site (`torusBlockBall`), regular after subtracting the gradient of a real potential (the domain
  `R̃_k` of MBM1 §6 with the closed bounds). It is invariant under real gradients
  (`IsLocallyGaugeRegular.add_gradient`) and stable under adding regular fields
  (`IsLocallyGaugeRegular.add_isLocallyRegular`).
* **Real fields of small curvature lie in the domain**
  (`exists_isLocallyGaugeRegular_lineLandauMinimizer`; MBM1 Theorem 6.1, first assertion):
  `|curl A| ≤ p` gives `H A` in the domain with bounds `C p`, `C` depending on `d`, `θ`, `R`
  only.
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
and bounds `t₁, t₂, t₃`: `n ‖B‖ ≤ t₁`, `n ‖n (B(· + e_α) - B)‖ ≤ t₂`, and for displacements
`|r| ≤ n` the `n`-scaled differences change by at most `t₃ (|r| / n)^θ` times `n⁻¹`, at the sites
for which all the sites involved lie in `S`. -/
def IsLocallyRegular (n : ℕ) (S : Set (ι → ZMod m)) (θ t₁ t₂ t₃ : ℝ)
    (B : LatticeLink (ι → ZMod m) ι → ℂ) : Prop :=
  (∀ y ∈ S, ∀ μ, (n : ℝ) * ‖B ⟨y, μ⟩‖ ≤ t₁) ∧
  (∀ y ∈ S, ∀ α, y + Pi.single α 1 ∈ S → ∀ μ,
    (n : ℝ) * ‖(n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)‖ ≤ t₂) ∧
  (∀ (y : ι → ZMod m) (r : ι → ℤ) (α μ : ι), ∑ σ, |(r σ : ℝ)| ≤ n → y ∈ S →
    y + Pi.single α 1 ∈ S → y + (fun σ ↦ (r σ : ZMod m)) ∈ S →
    y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1 ∈ S →
    (n : ℝ) * ‖(n : ℂ) * (B ⟨y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1, μ⟩ -
        B ⟨y + fun σ ↦ (r σ : ZMod m), μ⟩) -
      (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)‖ ≤
      t₃ * ((∑ σ, |(r σ : ℝ)|) / n) ^ θ)

variable {n : ℕ} {S S' : Set (ι → ZMod m)} {θ t₁ t₂ t₃ t₁' t₂' t₃' : ℝ}
  {B B' : LatticeLink (ι → ZMod m) ι → ℂ}

theorem IsLocallyRegular.mono (h : IsLocallyRegular n S θ t₁ t₂ t₃ B) (hS : S' ⊆ S)
    (h₁ : t₁ ≤ t₁') (h₂ : t₂ ≤ t₂') (h₃ : t₃ ≤ t₃') :
    IsLocallyRegular n S' θ t₁' t₂' t₃' B := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy μ ↦ (h1 y (hS hy) μ).trans h₁,
    fun y hy α hyα μ ↦ (h2 y (hS hy) α (hS hyα) μ).trans h₂,
    fun y r α μ hr hy hyα hyr hyrα ↦ (h3 y r α μ hr (hS hy) (hS hyα) (hS hyr) (hS hyrα)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg (div_nonneg
    (sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)) _)

theorem isLocallyRegular_zero {t₁ t₂ t₃ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (h₃ : 0 ≤ t₃) :
    IsLocallyRegular n S θ t₁ t₂ t₃ (0 : LatticeLink (ι → ZMod m) ι → ℂ) := by
  refine ⟨fun y _ μ ↦ ?_, fun y _ α _ μ ↦ ?_, fun y r α μ _ _ _ _ _ ↦ ?_⟩
  · simp only [Pi.zero_apply, norm_zero, mul_zero]; exact h₁
  · simp only [Pi.zero_apply, sub_self, mul_zero, norm_zero]; exact h₂
  · simp only [Pi.zero_apply, sub_self, mul_zero, norm_zero]
    exact mul_nonneg h₃ (Real.rpow_nonneg (div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Nat.cast_nonneg _)) _)

/-- **Local regularity is additive.** -/
theorem IsLocallyRegular.add (h : IsLocallyRegular n S θ t₁ t₂ t₃ B)
    (h' : IsLocallyRegular n S θ t₁' t₂' t₃' B') :
    IsLocallyRegular n S θ (t₁ + t₁') (t₂ + t₂') (t₃ + t₃') (B + B') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨fun y hy μ ↦ ?_, fun y hy α hyα μ ↦ ?_, fun y r α μ hr hy hyα hyr hyrα ↦ ?_⟩
  · calc (n : ℝ) * ‖(B + B') ⟨y, μ⟩‖ ≤ n * ‖B ⟨y, μ⟩‖ + n * ‖B' ⟨y, μ⟩‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hn
      _ ≤ t₁ + t₁' := add_le_add (h1 y hy μ) (h1' y hy μ)
  · have e : (n : ℂ) * ((B + B') ⟨y + Pi.single α 1, μ⟩ - (B + B') ⟨y, μ⟩) =
        (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩) +
          (n : ℂ) * (B' ⟨y + Pi.single α 1, μ⟩ - B' ⟨y, μ⟩) := by
      simp only [Pi.add_apply]; ring
    rw [e]
    set X := (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)
    set Y := (n : ℂ) * (B' ⟨y + Pi.single α 1, μ⟩ - B' ⟨y, μ⟩)
    calc (n : ℝ) * ‖X + Y‖ ≤ n * (‖X‖ + ‖Y‖) := mul_le_mul_of_nonneg_left (norm_add_le X Y) hn
      _ = n * ‖X‖ + n * ‖Y‖ := by ring
      _ ≤ t₂ + t₂' := add_le_add (h2 y hy α hyα μ) (h2' y hy α hyα μ)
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
    exact add_le_add (h3 y r α μ hr hy hyα hyr hyrα) (h3' y r α μ hr hy hyα hyr hyrα)

/-- **Local regularity is homogeneous.** -/
theorem IsLocallyRegular.smul (h : IsLocallyRegular n S θ t₁ t₂ t₃ B) (c : ℂ) :
    IsLocallyRegular n S θ (‖c‖ * t₁) (‖c‖ * t₂) (‖c‖ * t₃) (c • B) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy μ ↦ ?_, fun y hy α hyα μ ↦ ?_, fun y r α μ hr hy hyα hyr hyrα ↦ ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h1 y hy μ) (norm_nonneg _)
  · have e : (n : ℂ) * ((c • B) ⟨y + Pi.single α 1, μ⟩ - (c • B) ⟨y, μ⟩) =
        c * ((n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h2 y hy α hyα μ) (norm_nonneg _)
  · set rZ : ι → ZMod m := fun σ ↦ (r σ : ZMod m)
    have e : (n : ℂ) * ((c • B) ⟨y + rZ + Pi.single α 1, μ⟩ - (c • B) ⟨y + rZ, μ⟩) -
        (n : ℂ) * ((c • B) ⟨y + Pi.single α 1, μ⟩ - (c • B) ⟨y, μ⟩) =
        c * ((n : ℂ) * (B ⟨y + rZ + Pi.single α 1, μ⟩ - B ⟨y + rZ, μ⟩) -
          (n : ℂ) * (B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩)) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, norm_mul, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3 y r α μ hr hy hyα hyr hyrα) (norm_nonneg _)

/-- **From scale `L n` to scale `n`**: regularity at scale `L n` with bounds `t₁, t₂, t₃` gives
regularity at scale `n` with the bounds `t₁ / L`, `t₂ / L²`, `t₃ / L^{2 + θ}`. -/
theorem IsLocallyRegular.of_mul_scale {L : ℕ} (hL : 0 < L) (hn : 0 < n)
    (h : IsLocallyRegular (L * n) S θ t₁ t₂ t₃ B) :
    IsLocallyRegular n S θ (t₁ / L) (t₂ / L ^ 2) (t₃ / (L : ℝ) ^ (2 + θ)) B := by
  obtain ⟨h1, h2, h3⟩ := h
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun y hy μ ↦ ?_, fun y hy α hyα μ ↦ ?_, fun y r α μ hr hy hyα hyr hyrα ↦ ?_⟩
  · have := h1 y hy μ
    push_cast at this
    rw [le_div_iff₀ hLR]
    linarith [this]
  · have := h2 y hy α hyα μ
    simp only [norm_mul, Nat.cast_mul, Complex.norm_natCast] at this
    rw [le_div_iff₀ (by positivity), norm_mul, Complex.norm_natCast]
    calc (n : ℝ) * ((n : ℝ) * ‖B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩‖) * L ^ 2
        = (L * n) * ((L : ℝ) * n * ‖B ⟨y + Pi.single α 1, μ⟩ - B ⟨y, μ⟩‖) := by ring
      _ ≤ t₂ := this
  · set rZ : ι → ZMod m := fun σ ↦ (r σ : ZMod m)
    set ρ := ∑ σ, |(r σ : ℝ)|
    have hρ : 0 ≤ ρ := sum_nonneg fun _ _ ↦ abs_nonneg _
    have hr' : ρ ≤ ((L * n : ℕ) : ℝ) := by
      push_cast
      exact hr.trans (le_mul_of_one_le_left hnR.le (by exact_mod_cast hL))
    have := h3 y r α μ hr' hy hyα hyr hyrα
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

end Regular

section Domain

variable {n N : ℕ} [NeZero n] [NeZero N]

variable (n N) in
/-- **The gauge domain**: `B = B₀ + B₁` with `B₁` regular on the whole torus and `B₀` real and,
on the ball of blocks of radius `R` about every coarse site, regular after subtracting the gradient
of a real potential (MBM1 §6, `R̃_k` with closed bounds). -/
def IsLocallyGaugeRegular (R θ t₁ t₂ t₃ : ℝ) (B : LatticeLink (ι → ZMod (n * N)) ι → ℂ) :
    Prop :=
  ∃ B₀ B₁ : LatticeLink (ι → ZMod (n * N)) ι → ℂ, B = B₀ + B₁ ∧ (∀ l, (B₀ l).im = 0) ∧
    IsLocallyRegular n Set.univ θ t₁ t₂ t₃ B₁ ∧
    ∀ z₀ : ι → ZMod N, ∃ ν : (ι → ZMod (n * N)) → ℝ,
      IsLocallyRegular n (torusBlockBall n N z₀ R) θ t₁ t₂ t₃
        fun l ↦ B₀ l - (gradient (Pi.single · 1) ν l : ℂ)

variable {R θ t₁ t₂ t₃ t₁' t₂' t₃' : ℝ} {B Z : LatticeLink (ι → ZMod (n * N)) ι → ℂ}

omit [NeZero n] [NeZero N] in
/-- **The domain is invariant under real gauge transformations.** -/
theorem IsLocallyGaugeRegular.add_gradient (h : IsLocallyGaugeRegular n N R θ t₁ t₂ t₃ B)
    (ω : (ι → ZMod (n * N)) → ℝ) :
    IsLocallyGaugeRegular n N R θ t₁ t₂ t₃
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
theorem IsLocallyGaugeRegular.add_isLocallyRegular (h : IsLocallyGaugeRegular n N R θ t₁ t₂ t₃ B)
    (hZ : IsLocallyRegular n Set.univ θ t₁' t₂' t₃' Z) (h₁ : 0 ≤ t₁') (h₂ : 0 ≤ t₂')
    (h₃ : 0 ≤ t₃') :
    IsLocallyGaugeRegular n N R θ (t₁ + t₁') (t₂ + t₂') (t₃ + t₃') (B + Z) := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  refine ⟨B₀, B₁ + Z, by rw [hB, add_assoc], hre, hB₁.add hZ, fun z₀ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := h₀ z₀
  exact ⟨ν, hν.mono le_rfl (le_add_of_nonneg_right h₁) (le_add_of_nonneg_right h₂)
    (le_add_of_nonneg_right h₃)⟩

end Domain

section Membership

/-- **Real fields of small curvature lie in the domain** (MBM1 Theorem 6.1, first assertion):
for `0 ≤ θ < 1` and `R` there is `C` such that for every odd `n`, every `N ≥ 2 (R + 1)` and every
real coarse field with `|curl A| ≤ p`, the fine field `H A` lies in the gauge domain with the
bounds `C p`. -/
theorem exists_isLocallyGaugeRegular_lineLandauMinimizer {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (R : ℝ) :
    ∃ C : ℝ, ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n → 2 * (R + 1) ≤ N →
      ∀ (A : LatticeLink (ι → ZMod N) ι → ℝ) (p : ℝ), 0 ≤ p →
        (∀ P, |curl (Pi.single · 1) A P| ≤ p) →
        IsLocallyGaugeRegular n N R θ (C * p) (C * p) (C * p)
          fun l ↦ (lineLandauMinimizer n N 1 A l : ℂ) := by
  obtain ⟨C, hC⟩ := exists_localGauge_lineLandauMinimizer ι hθ0 hθ1 R
  refine ⟨max C 0, fun n N _ _ hn hR A p hp hA ↦ ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hCp : 0 ≤ max C 0 * p := mul_nonneg (le_max_right _ _) hp
  refine ⟨fun l ↦ (lineLandauMinimizer n N 1 A l : ℂ), 0, by rw [add_zero], fun l ↦ by simp,
    isLocallyRegular_zero hCp hCp hCp, fun z₀ ↦ ?_⟩
  obtain ⟨G, ⟨ν, hGν⟩, h0, h1, h2⟩ := hC n N hn hR A z₀ p hp hA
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
  refine ⟨fun y hy μ ↦ ?_, fun y hy α hyα μ ↦ ?_, fun y r α μ hr hy hyα hyr hyrα ↦ ?_⟩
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
`C R^{n_P + n_R} ‖ζ‖_∞`, uniformly in the odd side, the level and the torus. -/
theorem exists_isLocallyRegular_weakenedFluctuation (L : ℕ) [NeZero L] (hL : Odd L) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (n N M K M' K' k : ℕ) [NeZero n] [NeZero N] [NeZero K]
      [NeZero K'], Odd n → M * K = L * N → 9 ≤ n * M → 2 ≤ K → M' * K' = N → 0 < M' →
      ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      rootParamCount ι * Real.log R ≤ γ / 2 * (L * M') →
      ∀ (s : (ι → ZMod K) → ℂ) (s' : (ι → ZMod K') → ℂ), (∀ a, ‖s a‖ ≤ R) →
      (∀ a, ‖s' a‖ ≤ R) →
      ∀ (ζ : LatticeLink (ι → ZMod (L * N)) ι → ℂ) (V : ℝ), 0 ≤ V → (∀ l, ‖ζ l‖ ≤ V) →
        IsLocallyRegular n Set.univ θ (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V)
          (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V)
          (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V)
          (weakenedFluctuation n L M K M' K' k s s' *ᵥ ζ) := by
  obtain ⟨C, γ, hC, hγ, h⟩ := exists_norm_weakenedFluctuation_mulVec_le (ι := ι) L hL hθ0 hθ1
  refine ⟨C, γ, hC, hγ, fun n N M K M' K' k _ _ _ _ hn hN h9 hK hN' hM' R hR hRγ hRγ' s s'
    hs hs' ζ V hV hζ ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := h n N M K M' K' k hn hN h9 hK hN' hM' R hR hRγ hRγ' s s' hs hs' ζ V hV
    hζ
  refine ⟨fun y _ μ ↦ ?_, fun y _ α _ μ ↦ ?_, fun y r α μ hr _ _ _ _ ↦ ?_⟩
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
    (hL : Odd L) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (n N M K M' K' k : ℕ) [NeZero n] [NeZero N] [NeZero K]
      [NeZero K'], Odd n → M * K = L * N → 9 ≤ n * M → 2 ≤ K → M' * K' = N → 0 < M' →
      ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      rootParamCount ι * Real.log R ≤ γ / 2 * (L * M') →
      ∀ (s : (ι → ZMod K) → ℂ) (s' : (ι → ZMod K') → ℂ), (∀ a, ‖s a‖ ≤ R) →
      (∀ a, ‖s' a‖ ≤ R) →
      ∀ (ζ : LatticeLink (ι → ZMod (L * N)) ι → ℂ) (V : ℝ), 0 ≤ V → (∀ l, ‖ζ l‖ ≤ V) →
      ∀ (ρ t₁ t₂ t₃ : ℝ) (B : LatticeLink (ι → ZMod (n * (L * N))) ι → ℂ),
        IsLocallyGaugeRegular n (L * N) ρ θ t₁ t₂ t₃ B → ∀ τ : ℂ,
        IsLocallyGaugeRegular n (L * N) ρ θ
          (t₁ + ‖τ‖ * (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V))
          (t₂ + ‖τ‖ * (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V))
          (t₃ + ‖τ‖ * (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V))
          (B + τ • (weakenedFluctuation n L M K M' K' k s s' *ᵥ ζ)) := by
  obtain ⟨C, γ, hC, hγ, h⟩ := exists_isLocallyRegular_weakenedFluctuation (ι := ι) L hL hθ0 hθ1
  refine ⟨C, γ, hC, hγ, fun n N M K M' K' k _ _ _ _ hn hN h9 hK hN' hM' R hR hRγ hRγ' s s'
    hs hs' ζ V hV hζ ρ t₁ t₂ t₃ B hB τ ↦ ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hT : 0 ≤ ‖τ‖ * (C * R ^ (minimizerParamCount ι + rootParamCount ι) * V) := by
    positivity
  exact hB.add_isLocallyRegular
    ((h n N M K M' K' k hn hN h9 hK hN' hM' R hR hRγ hRγ' s s' hs hs' ζ V hV hζ).smul τ)
    hT hT hT

end Membership

end LatticeGauge.Abelian
