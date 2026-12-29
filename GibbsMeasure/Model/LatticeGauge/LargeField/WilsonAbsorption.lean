/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentation
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary

/-!
# The parameter absorption of the last-annulus Wilson factor (Codex rs76)

T. Bałaban, CMP 122 (1989) 355, pp. 381–382 (local extraction `balaban1989/sections/1. The
Conclusion of the Operation R—Localization, Bounds, and Exponentiation.md`, lines 779–811): on a
bond `b` of the last annulus, `|V′(b) - 1| < 6 (100 M (L+1) R_j^{1+β₀})² ε + ¼ δ′_j` (line 805),
hence `|B′(b)| < 12 R_j⁴ ε + ½ δ′_j`; `ε = δ′_j / (24 R_j⁴)` gives `|B′(b)| < δ′_j` (line 807),
and the Wilson action yields `exp(-A₁² 48⁻² R_j⁻⁸ p₁²(g_j)) ≤ exp(-R_j⁻⁸ p₁²(g_j))` (line 811).

The coefficient `6 (100 M R_{j-N+1})²` of line 787 is false
(`LastAnnulusCounterexample.not_forall_norm_gaugeTransform_annulusFrame_sub_one_lt`). By Codex rs76
a filling bound of degree `< 4` in `R_j` is absorbed by the source's choice of a sufficiently small
coupling, so the printed `24` and `48⁻²` survive unchanged:

* `BalabanParameters.lengthR_lt`: `R_j < L t^r`, `t = log g_j⁻²` (rs76 (5.2); the lower bound is
  `le_lengthR`).
* `BalabanParameters.le_lengthR_rpow`: `B ≤ R_j^s` once `t ≥ max 1 (B^{1/(r s)})`.
* **the filling absorption** `BalabanParameters.le_lengthR_pow_four`: the filling input
  `F ≤ A R_j^p` with `p < 4` gives `F ≤ R_j⁴` once `t ≥ max 1 (A^{1/(r (4-p))})`; in the form of
  rs76 (5.6), `F ≤ 3 C² R_j^{2+2β₀}` (`C = 100 M L (L+1)`, `β₀ < 1`) gives `F ≤ 3 R_j⁴` once
  `t ≥ max 1 (C^{1/(r(1-β₀))})` (`BalabanParameters.le_three_mul_lengthR_pow_four`).
* **the constructed cutoff** (rs76 (5.19)): `le_log_inv_sq_of_le_exp` (`g ≤ exp(-T/2)` gives
  `log g⁻² ≥ T`) and `BalabanParameters.exists_coupling_cutoff_le_lengthR_pow_four`.
* **the background** `background_remainder_le` (rs76 (5.7)–(5.12)): the two frames and the
  link contribute `≤ δ′_j/8` once `t ≥ (8 H)^{1/η}`; `η > 0` under the source's waiting condition
  `ν ≥ 2 p₀ + 4 r` (`sub_pos_of_waiting`).
* `norm_argSelfAdjoint_lt_of_norm_sub_one_le`: the threshold of line 807, with the printed
  `24 R_j⁴`; `wilson_factor_eq`, `wilson_factor_le`: line 811 with the printed `48⁻²`.

**Scope.** These are the scalar and one-link steps of lines 779–811 with the filling bound and the
background remainder as explicit inputs: a reduction, NOT the source statement. The corrected
filling `F ≤ 3 D²` holds for actual nested boxes (Codex rs73, rs78;
`exists_wordHomotopy_annulusWord_loop`, fed to these steps by
`norm_argSelfAdjoint_lt_of_annulusWord`, both in `LargeField/ShellFilling`); for non-box (e.g.
solid-torus) components the printed local argument has a gap (Codex rs79; Divergences
RS44-FILLING).
-/

@[expose] public section

namespace LatticeGauge

namespace BalabanParameters

/-- **The length is less than `L` times its target** (Codex rs76 (5.2)): for `t = log y ≥ 1`,
`R(y) < L t^r`. -/
theorem lengthR_lt (𝔭 : BalabanParameters) {L : ℕ} (hL : 2 ≤ L) {y : ℝ}
    (hy : 1 ≤ Real.log y) : (𝔭.lengthR L y : ℝ) < L * Real.log y ^ 𝔭.r := by
  have h1 : 1 ≤ Real.log y ^ 𝔭.r := one_le_pow₀ hy
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  unfold lengthR
  rcases le_or_gt ⌈Real.log y ^ 𝔭.r⌉₊ 1 with h | h
  · rw [Nat.clog_of_right_le_one h L, pow_zero, Nat.cast_one]
    nlinarith
  · have hlt : ((L ^ (Nat.clog L ⌈Real.log y ^ 𝔭.r⌉₊).pred : ℕ) : ℝ) < Real.log y ^ 𝔭.r :=
      Nat.lt_ceil.1 (Nat.pow_pred_clog_lt_self (by omega) h)
    have hpos := Nat.clog_pos (by omega : 1 < L) h
    rw [← Nat.succ_pred_eq_of_pos hpos, pow_succ']
    push_cast at hlt ⊢
    exact mul_lt_mul_of_pos_left hlt (by linarith)

theorem lengthR_pos (𝔭 : BalabanParameters) {L : ℕ} (hL : 0 < L) (y : ℝ) :
    (0 : ℝ) < 𝔭.lengthR L y := by
  unfold lengthR
  exact_mod_cast pow_pos hL _

/-- **The length dominates a power** (Codex rs76 (5.5)): for `s > 0`, `B ≥ 0` and
`t = log y ≥ max 1 (B^{1/(r s)})`, `B ≤ R(y)^s`. -/
theorem le_lengthR_rpow (𝔭 : BalabanParameters) {L : ℕ} (hL : 1 < L) (hr : 0 < 𝔭.r) {s B : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) {y : ℝ} (hy : max 1 (B ^ (1 / (𝔭.r * s))) ≤ Real.log y) :
    B ≤ (𝔭.lengthR L y : ℝ) ^ s := by
  have ht : 1 ≤ Real.log y := (le_max_left _ _).trans hy
  have hrs : 0 < (𝔭.r : ℝ) * s := mul_pos (by exact_mod_cast hr) hs
  calc B = (B ^ (1 / ((𝔭.r : ℝ) * s))) ^ ((𝔭.r : ℝ) * s) := by
        rw [← Real.rpow_mul hB, one_div_mul_cancel hrs.ne', Real.rpow_one]
    _ ≤ Real.log y ^ ((𝔭.r : ℝ) * s) :=
        Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hy) hrs.le
    _ = (Real.log y ^ 𝔭.r) ^ s := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    _ ≤ (𝔭.lengthR L y : ℝ) ^ s :=
        Real.rpow_le_rpow (by positivity) (𝔭.le_lengthR hL y) hs.le

/-- **The filling absorption** (Codex rs76 §5.2, the filling bound an explicit input): a filling
bound `F ≤ A R^p` of degree `p < 4` in the length `R = R(y)` gives `F ≤ R⁴` once
`t = log y ≥ max 1 (A^{1/(r (4 - p))})`. -/
theorem le_lengthR_pow_four (𝔭 : BalabanParameters) {L : ℕ} (hL : 1 < L) (hr : 0 < 𝔭.r)
    {A p : ℝ} (hA : 0 ≤ A) (hp : p < 4) {y : ℝ}
    (hy : max 1 (A ^ (1 / (𝔭.r * (4 - p)))) ≤ Real.log y) {F : ℝ}
    (hF : F ≤ A * (𝔭.lengthR L y : ℝ) ^ p) : F ≤ (𝔭.lengthR L y : ℝ) ^ 4 := by
  have hR0 := 𝔭.lengthR_pos (L := L) (by omega) y
  have h := 𝔭.le_lengthR_rpow hL hr (by linarith : (0 : ℝ) < 4 - p) hA hy
  calc F ≤ A * (𝔭.lengthR L y : ℝ) ^ p := hF
    _ ≤ (𝔭.lengthR L y : ℝ) ^ (4 - p) * (𝔭.lengthR L y : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hR0.le _)
    _ = (𝔭.lengthR L y : ℝ) ^ ((4 : ℕ) : ℝ) := by
        rw [← Real.rpow_add hR0, sub_add_cancel]
        norm_num
    _ = (𝔭.lengthR L y : ℝ) ^ 4 := Real.rpow_natCast _ 4

/-- **The filling absorption in the form of Codex rs76 (5.6)**: the filling input
`F ≤ 3 C² R^{2 + 2β₀}` (`C = 100 M L (L + 1)`, `0 ≤ β₀ < 1`) gives `F ≤ 3 R⁴` (hence `≤ 6 R⁴`)
once `t = log y ≥ max 1 (C^{1/(r(1-β₀))})`. -/
theorem le_three_mul_lengthR_pow_four (𝔭 : BalabanParameters) {L : ℕ} (hL : 1 < L)
    (hr : 0 < 𝔭.r) {C β₀ : ℝ} (hC : 0 ≤ C) (hβ : β₀ < 1) {y : ℝ}
    (hy : max 1 (C ^ (1 / (𝔭.r * (1 - β₀)))) ≤ Real.log y) {F : ℝ}
    (hF : F ≤ 3 * C ^ 2 * (𝔭.lengthR L y : ℝ) ^ (2 + 2 * β₀)) :
    F ≤ 3 * (𝔭.lengthR L y : ℝ) ^ 4 := by
  have hR0 := 𝔭.lengthR_pos (L := L) (by omega) y
  have h := 𝔭.le_lengthR_rpow hL hr (by linarith : (0 : ℝ) < 1 - β₀) hC hy
  set R : ℝ := (𝔭.lengthR L y : ℝ)
  have hR4 : R ^ (1 - β₀) * R ^ (1 - β₀) * R ^ (2 + 2 * β₀) = R ^ 4 := by
    rw [← Real.rpow_add hR0, ← Real.rpow_add hR0,
      show 1 - β₀ + (1 - β₀) + (2 + 2 * β₀) = ((4 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  calc F ≤ 3 * C ^ 2 * R ^ (2 + 2 * β₀) := hF
    _ ≤ 3 * (R ^ (1 - β₀) * R ^ (1 - β₀)) * R ^ (2 + 2 * β₀) := by
        gcongr
        rw [sq]
        exact mul_le_mul h h hC (Real.rpow_nonneg hR0.le _)
    _ = 3 * R ^ 4 := by rw [mul_assoc, hR4]

end BalabanParameters

/-- **The coupling cutoff is constructed** (Codex rs76 (5.19)): every `0 < g ≤ exp(-T/2)` has
`log g⁻² ≥ T`. -/
theorem le_log_inv_sq_of_le_exp (T : ℝ) {g : ℝ} (hg : 0 < g) (hgT : g ≤ Real.exp (-T / 2)) :
    T ≤ Real.log (g ^ 2)⁻¹ := by
  rw [Real.log_inv, Real.log_pow]
  have := Real.log_le_log hg hgT
  rw [Real.log_exp] at this
  push_cast
  linarith

namespace BalabanParameters

/-- **The filling absorption at a constructed coupling cutoff** (Codex rs76 (5.6), (5.19)): for a
filling degree `p < 4` and constant `A ≥ 0` there is `γ > 0` such that, at every coupling
`0 < g ≤ γ`, every filling input `F ≤ A R(g⁻²)^p` gives `F ≤ R(g⁻²)⁴`. -/
theorem exists_coupling_cutoff_le_lengthR_pow_four (𝔭 : BalabanParameters) {L : ℕ} (hL : 1 < L)
    (hr : 0 < 𝔭.r) {A p : ℝ} (hA : 0 ≤ A) (hp : p < 4) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ g : ℝ, 0 < g → g ≤ γ → ∀ F : ℝ,
      F ≤ A * (𝔭.lengthR L (g ^ 2)⁻¹ : ℝ) ^ p → F ≤ (𝔭.lengthR L (g ^ 2)⁻¹ : ℝ) ^ 4 :=
  ⟨Real.exp (-max 1 (A ^ (1 / (𝔭.r * (4 - p)))) / 2), Real.exp_pos _, fun _ hg hgγ _ hF ↦
    𝔭.le_lengthR_pow_four hL hr hA hp (le_log_inv_sq_of_le_exp _ hg hgγ) hF⟩

end BalabanParameters

/-- **The threshold `δ′/(24 R⁴)` of CMP 122 (1989) 355, p. 382, line 807** (reduction, with the
filling and the background remainder as inputs): if `‖V - 1‖ ≤ F ε + κ` with `F ≤ 3 R⁴`,
`κ ≤ δ′/8` and the printed `ε = δ′/(24 R⁴)`, then `‖V - 1‖ ≤ δ′/4` and the argument
`B = arg V` (the source's `B′(b)`) has `‖B‖ < δ′` (`‖arg V‖ ≤ π/2 ‖V - 1‖`). -/
theorem norm_argSelfAdjoint_lt_of_norm_sub_one_le {A : Type*} [CStarAlgebra A] {V : unitary A}
    {F κ R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hV : ‖(V : A) - 1‖ ≤ F * (δ / (24 * R ^ 4)) + κ)
    (hF : F ≤ 3 * R ^ 4) (hκ : κ ≤ δ / 8) :
    ‖(V : A) - 1‖ ≤ δ / 4 ∧ ‖Unitary.argSelfAdjoint V‖ < δ := by
  have hR4 : 0 < R ^ 4 := by positivity
  have hε : 0 ≤ δ / (24 * R ^ 4) := by positivity
  have h1 : F * (δ / (24 * R ^ 4)) ≤ δ / 8 := by
    calc F * (δ / (24 * R ^ 4)) ≤ 3 * R ^ 4 * (δ / (24 * R ^ 4)) :=
          mul_le_mul_of_nonneg_right hF hε
      _ = δ / 8 := by field_simp; ring
  have h2 : ‖(V : A) - 1‖ ≤ δ / 4 := by linarith
  refine ⟨h2, (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one V).trans_lt ?_⟩
  have hπ := Real.pi_lt_four
  nlinarith [norm_nonneg ((V : A) - 1)]

/-- **The Wilson factor of CMP 122 (1989) 355, p. 382, line 811** with the printed `48⁻²`: at the
threshold `δ′/(24 R⁴)` with `δ′ = A₁ g P` (`P = p₁(g)`),
`exp(-¼ g⁻² (δ′/(24 R⁴))²) = exp(-A₁² 48⁻² R⁻⁸ P²)`. -/
theorem wilson_factor_eq {g A₁ P R : ℝ} (hg : g ≠ 0) (hR : R ≠ 0) :
    Real.exp (-(1 / 4 * (1 / g ^ 2) * (A₁ * g * P / (24 * R ^ 4)) ^ 2)) =
      Real.exp (-(A₁ ^ 2 * (48 : ℝ)⁻¹ ^ 2 * (R ^ 8)⁻¹ * P ^ 2)) := by
  congr 1
  field_simp
  ring

/-- **The comparison of line 811**: for `A₁ ≥ 48` the Wilson factor is at most
`exp(-R⁻⁸ P²)`. -/
theorem wilson_factor_le {g A₁ P R : ℝ} (hg : g ≠ 0) (hR : R ≠ 0) (hA : 48 ≤ A₁) :
    Real.exp (-(1 / 4 * (1 / g ^ 2) * (A₁ * g * P / (24 * R ^ 4)) ^ 2)) ≤
      Real.exp (-((R ^ 8)⁻¹ * P ^ 2)) := by
  rw [wilson_factor_eq hg hR]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h1 : 1 ≤ A₁ ^ 2 * (48 : ℝ)⁻¹ ^ 2 := by
    rw [← mul_pow, one_le_sq_iff_one_le_abs, abs_of_nonneg (by positivity)]
    rw [le_mul_inv_iff₀ (by norm_num)]
    linarith
  have h0 : 0 ≤ (R ^ 8)⁻¹ * P ^ 2 := by positivity
  calc (R ^ 8)⁻¹ * P ^ 2 = 1 * ((R ^ 8)⁻¹ * P ^ 2) := (one_mul _).symm
    _ ≤ A₁ ^ 2 * (48 : ℝ)⁻¹ ^ 2 * ((R ^ 8)⁻¹ * P ^ 2) := mul_le_mul_of_nonneg_right h1 h0
    _ = A₁ ^ 2 * (48 : ℝ)⁻¹ ^ 2 * (R ^ 8)⁻¹ * P ^ 2 := by ring

/-- **The waiting exponent leaves room** (Codex rs76 (5.11)): under the source's waiting condition
`ν ≥ 2 p₀ + 4 r` (CMP 122 (1989) 355, line 243 in dimension four), `p₀, p₁ ≥ 0`, `r > 0`, `β₀ < 1`,
the exponent `η = ν - (r (1 + β₀) + p₀ - p₁)` is positive. -/
theorem sub_pos_of_waiting {ν r β₀ p₀ p₁ : ℝ} (hν : 2 * p₀ + 4 * r ≤ ν) (hp₀ : 0 ≤ p₀)
    (hp₁ : 0 ≤ p₁) (hr : 0 < r) (hβ : β₀ < 1) : 0 < ν - (r * (1 + β₀) + p₀ - p₁) := by
  nlinarith [mul_lt_mul_of_pos_left hβ hr]

/-- **The background remainder of line 805 is at most `δ′/8`** (Codex rs76 (5.7)–(5.12), the
source's inputs explicit): the root paths have length `K ≤ 5 C N^{β₀} R` (`C ≥ 1`, `1 ≤ N ≤ R`), the
background links are within `a ≤ c L^{-N} ε_j` of `1` (`ε_j = A₀ g t^{p₀}`), the waiting gives
`L^{-N} ≤ t^{-ν}`, `R ≤ L t^r`, and `t ≥ (8 H)^{1/η}` with `H = 11 C c (A₀/A₁) L^{1+β₀}`,
`η = ν - (r (1 + β₀) + p₀ - p₁) > 0` (`sub_pos_of_waiting`). Then the two frames and the link
contribute `(2 K + 1) a ≤ δ′_j / 8`, `δ′_j = A₁ g t^{p₁}`. -/
theorem background_remainder_le {L t R C c A₀ A₁ g β₀ ν r p₀ p₁ K a : ℝ} {N : ℕ} (hL : 0 < L)
    (ht : 1 ≤ t) (hR1 : 1 ≤ R) (hRt : R ≤ L * t ^ r) (hC : 1 ≤ C) (hc : 0 ≤ c) (hA₀ : 0 ≤ A₀)
    (hA₁ : 0 < A₁) (hg : 0 < g) (hβ₀ : 0 ≤ β₀) (hN : 1 ≤ N) (hNR : (N : ℝ) ≤ R) (hK0 : 0 ≤ K)
    (hK : K ≤ 5 * C * (N : ℝ) ^ β₀ * R) (ha : a ≤ c * L ^ (-(N : ℝ)) * (A₀ * g * t ^ p₀))
    (hwait : L ^ (-(N : ℝ)) ≤ t ^ (-ν)) (hη : 0 < ν - (r * (1 + β₀) + p₀ - p₁))
    (hT : (8 * (11 * C * c * (A₀ / A₁) * L ^ (1 + β₀))) ^ (1 / (ν - (r * (1 + β₀) + p₀ - p₁)))
      ≤ t) : (2 * K + 1) * a ≤ A₁ * g * t ^ p₁ / 8 := by
  set η := ν - (r * (1 + β₀) + p₀ - p₁) with hηdef
  set H := 11 * C * c * (A₀ / A₁) * L ^ (1 + β₀) with hH
  have ht0 : 0 < t := by linarith
  have hR0 : 0 < R := by linarith
  have hH0 : 0 ≤ H := by positivity
  -- the path factor
  have hX1 : 1 ≤ C * (N : ℝ) ^ β₀ * R :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC
      (Real.one_le_rpow (by exact_mod_cast hN) hβ₀)) hR1
  have hX : C * (N : ℝ) ^ β₀ * R ≤ C * (L ^ (1 + β₀) * t ^ (r * (1 + β₀))) := by
    have h1 : (N : ℝ) ^ β₀ * R ≤ R ^ (1 + β₀) := by
      rw [Real.rpow_add hR0, Real.rpow_one, mul_comm R]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hNR hβ₀) hR0.le
    have h2 : R ^ (1 + β₀) ≤ L ^ (1 + β₀) * t ^ (r * (1 + β₀)) := by
      rw [Real.rpow_mul ht0.le, ← Real.mul_rpow hL.le (Real.rpow_nonneg ht0.le _)]
      exact Real.rpow_le_rpow hR0.le hRt (by linarith)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
  have hK1 : 2 * K + 1 ≤ 11 * (C * (L ^ (1 + β₀) * t ^ (r * (1 + β₀)))) := by linarith
  -- the background factor
  have ha' : a ≤ c * (A₀ * g * t ^ p₀) * t ^ (-ν) := by
    calc a ≤ c * L ^ (-(N : ℝ)) * (A₀ * g * t ^ p₀) := ha
      _ ≤ c * t ^ (-ν) * (A₀ * g * t ^ p₀) := by gcongr
      _ = c * (A₀ * g * t ^ p₀) * t ^ (-ν) := by ring
  have ha0 : 0 ≤ c * (A₀ * g * t ^ p₀) * t ^ (-ν) := by positivity
  -- the combination: `H t^{-η} δ′`
  have hpow : t ^ (r * (1 + β₀)) * t ^ p₀ * t ^ (-ν) = t ^ (-η) * t ^ p₁ := by
    rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0, hηdef]
    congr 1
    ring
  have hcomb : 11 * (C * (L ^ (1 + β₀) * t ^ (r * (1 + β₀)))) *
      (c * (A₀ * g * t ^ p₀) * t ^ (-ν)) = H * t ^ (-η) * (A₁ * g * t ^ p₁) := by
    have hA : A₁⁻¹ * A₁ = 1 := inv_mul_cancel₀ hA₁.ne'
    rw [hH, div_eq_mul_inv]
    linear_combination (11 * C * L ^ (1 + β₀) * c * A₀ * g) * hpow -
      (11 * C * c * A₀ * L ^ (1 + β₀) * t ^ (-η) * g * t ^ p₁) * hA
  -- the cutoff
  have hHt : H * t ^ (-η) ≤ 1 / 8 := by
    have h8 : 8 * H ≤ t ^ η := by
      calc 8 * H = ((8 * H) ^ (1 / η)) ^ η := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one]
        _ ≤ t ^ η := Real.rpow_le_rpow (by positivity) hT hη.le
    rw [Real.rpow_neg ht0.le]
    have htη : 0 < t ^ η := Real.rpow_pos_of_pos ht0 _
    rw [← div_eq_mul_inv, div_le_iff₀ htη]
    linarith
  have hδ0 : 0 ≤ A₁ * g * t ^ p₁ := by positivity
  calc (2 * K + 1) * a ≤ (2 * K + 1) * (c * (A₀ * g * t ^ p₀) * t ^ (-ν)) :=
        mul_le_mul_of_nonneg_left ha' (by linarith)
    _ ≤ 11 * (C * (L ^ (1 + β₀) * t ^ (r * (1 + β₀)))) * (c * (A₀ * g * t ^ p₀) * t ^ (-ν)) :=
        mul_le_mul_of_nonneg_right hK1 ha0
    _ = H * t ^ (-η) * (A₁ * g * t ^ p₁) := hcomb
    _ ≤ 1 / 8 * (A₁ * g * t ^ p₁) := mul_le_mul_of_nonneg_right hHt hδ0
    _ = A₁ * g * t ^ p₁ / 8 := by ring

end LatticeGauge
