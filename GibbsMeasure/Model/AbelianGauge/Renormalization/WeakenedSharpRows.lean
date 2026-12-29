/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SharpRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PairTransportGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConnectionHolomorphic
public import GibbsMeasure.Model.ChamberDirac.WeakenedHolderGauge
public import GibbsMeasure.Model.ChamberDirac.WeakenedChargeConjugation
public import GibbsMeasure.Model.ChamberDirac.WeakenedFamiliesGauge
public import GibbsMeasure.Model.LatticeGauge.MultiscalePerturbation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShell
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The field map `H_k^#` of the weakened mean field and its shift `J_k^#` along a contour

NLM1 §5.3: `J_k^#(s'', B, Z) = H_k^#(s'', B + Z) - H_k^#(s'', B)` with
`H_k^# Φ = (H_k Φ, δ_{α,B} H_k Φ)` on the ordinary legs and the Hölder pairs (the columns of
`AffineSignedPerm.evalMatrix H δ_U`). Here `H_k(s'', B)` is the weakened mean field
(`weakenedMeanField`) at the cell connection of a link connection `B`, and the Hölder phases are
the pair transports `U_B(x, x')` (`pairTransport`). The Hölder weight is the source's `d_X^α`,
`d_X = max(|c - c'|_∞, η_k)` (QED3.tex 31a47c5 l.6781, 8563; `η_k = 1/ℓ₁`).

* `norm_pairTransport_mul_circleExp_sub_one_le_holderScale`: on the source's short pairs (sup
  distance at most `ℓ₁`) the gauged pair phases `U_A` are within `6 |q| ℓ₁ (θ₀ + θ₁) d_X^α` of one
  (`norm_pairTransport_mul_circleExp_sub_one_le_of_near`): the phase premise of the short-pair
  clause of `WeakenedHolderGaugeBounds` at `U = U_A`.
* `sum_norm_evalMatrix_weakenedMeanField_le` (`|H_k^#|_{1,∞} ≤ 4 ρ_c C_w`): at a link field `B`
  within `θ₁` of a real reference `A₀` that is within `θ₀` of the local gauges `dν_k` near the
  enlarged cubes, at the source's coarse phases `e^{iqτ_c B}` (`ρ_c = e^{|q| Λ_c θ₁}`), the rows of
  `H^#(B) = Ĥ^#(B) R_B` are at most `4 ρ_c C_w` (`weakenedMeanField_coarsePhase`,
  `sum_norm_transpose_evalMatrix_mul_diagonal_le`); at `τ_c = 0` the rows of the transported
  `Ĥ^#(B)` are at most `4 C_w`. The ordinary rows are `WeakenedHolderGaugeBounds` (one constant
  set); the source's short pairs (`d_X < 1`) are its short-pair Hölder clause at `U = U_A`
  (`norm_pairTransport_mul_circleExp_sub_one_le_holderScale`, `θ = 6 |q| ℓ₁ (θ₀ + θ₁)`); the long
  pairs
  (`d_X ≥ 1`) have `1 ≤ d_X^α` and `|U| ≤ e^{|q| 3 s_c θ₁} ≤ 3`
  (`Matrix.sum_norm_holderQuotient_mul_apply_le_of_one_le`). The two transport conditions hold in
  NLM1's charge regime (`AbelianGauge.transport_hypotheses_le`). With the same constants, the
  barred rows (`H̄(B) = 𝖢⁻¹ H(-B) 𝖢`, `barWeakenedMeanField`, Hölder phases `U_{-B}`) obey the same
  bound for any `𝖢^{±1}` with rows of norm at most one: `H(-B)` is `H(B)` at the charge `-q`, and
  the conjugation keeps row norms (`sum_norm_evalMatrix_one_kronecker_conj_le`).
* `sum_norm_evalMatrix_weakenedMeanField_sub_le` (`|J_k^#|_{1,∞} ≤ 16 ρ_c C_w e^{3/4 - 9ε/2}`):
  along a contour `t ↦ B t`, holomorphic on the disc `|t| < r₁` and within `θ₁` of `A₀`, at the
  source's coarse phases `e^{iqτ_c B t}` (fine phases `e^{iqτ_f B t}`, `τ = τ_f + τ_c ∘ β₁` the
  transported map, `τ_c` real of length `Λ_c`, `ρ_c = e^{|q| Λ_c θ₁}`): the Cauchy estimate in the
  moving frame `R_{B t}` (`sum_norm_evalMatrix_mul_diagonal_sub_le`,
  `weakenedMeanField_coarsePhase`) of the rows `4 C_w` of the transported `Ĥ^#(B t)`; the barred
  rows likewise (`sum_norm_evalMatrix_one_kronecker_conj_sub_le`). At `τ_c = 0` it is the bound at
  coarse phases `1`.
* `sum_norm_fromBlocks_smul_pauli_one_apply`: NLM1's charge conjugation `𝖢 = iγ₂` and its
  inverse `-𝖢` have rows of norm one (witness).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §5.2 (`H_k^#`, `J_k^#`) and §5.3
  (`|H_k^#|_{1,∞} ≤ 4 C_w`, `|J_k^#|_{1,∞} ≤ 16 C_w e^{3/4 - 9ε/2}`).
* FBM1: *Chamber fermion locality and local integration*, Propositions 4.1 and 4.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix Metric LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
  ChamberDirac AffineSignedPerm
open scoped Kronecker NNReal

namespace AbelianGauge.Extraction

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The Hölder scale of a long pair**: `ℓ < d` gives `1 ≤ (max d 1 / ℓ)^α`, `0 ≤ α`. -/
theorem one_le_rpow_max_div_of_lt {d ℓ α : ℝ} (hℓ : 0 < ℓ) (hd : ℓ < d) (hα : 0 ≤ α) :
    1 ≤ (max d 1 / ℓ) ^ α :=
  Real.one_le_rpow ((one_le_div hℓ).2 (hd.le.trans (le_max_left _ _))) hα

/-- **The Hölder scale of a short pair**: `d ≤ ℓ`, `1 ≤ ℓ` and `α ≤ 1` give
`d / ℓ ≤ (max d 1 / ℓ)^α`. -/
theorem div_le_rpow_max_div {d ℓ α : ℝ} (hℓ : 1 ≤ ℓ) (hd : d ≤ ℓ) (hα : α ≤ 1) :
    d / ℓ ≤ (max d 1 / ℓ) ^ α := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hx0 : 0 < max d 1 / ℓ := div_pos (lt_max_of_lt_right one_pos) hℓ0
  have hx1 : max d 1 / ℓ ≤ 1 := (div_le_one hℓ0).2 (max_le hd hℓ)
  calc d / ℓ ≤ max d 1 / ℓ := div_le_div_of_nonneg_right (le_max_left _ _) hℓ0.le
    _ = (max d 1 / ℓ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (max d 1 / ℓ) ^ α := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hα

/-- **The gauged pair phase near a pure gauge** (RN1 §3.2 at the carrier's references): if the
real reference `A₀` is within `θ₀` of `dν_k` on the links within `3 L ℓ₁` of the enlarged cube
`k`, `A` is within `θ₁` of `A₀`, a site `c₀` over the enlarged cube has
`d(c₀, c) + d(c, c') ≤ 3 L ℓ₁` and `|q| d(c, c') (θ₀ + θ₁) ≤ 1`, then
`|U_A(c, c') e^{iqν_k(c)} e^{-iqν_k(c')} - 1| ≤ 2 |q| d(c, c') (θ₀ + θ₁)` (`ℓ¹` distances `d`;
`norm_pairTransport_mul_circleExp_sub_one_le`). -/
theorem norm_pairTransport_mul_circleExp_sub_one_le_of_near {N K sc L ℓ₁ : ℕ} [NeZero N]
    {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {A₀ : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ}
    {ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → ℝ} {θ₀ θ₁ q : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hA₀ : ∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧
        x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    {A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ} (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁)
    {c₀ c c' : Fin 3 → ZMod N} {k : Fin 3 → ZMod K}
    (hk : c₀ ∈ cubeSites sc K (cubeNeighbours k))
    (hnear : torusDist c₀ c + torusDist c c' ≤ 3 * (L * ℓ₁))
    (hqs : |q| * (torusDist c c' * (θ₀ + θ₁)) ≤ 1) :
    ‖pairTransport q (fun l ↦ A (LatticeLink.equivCubicalCell l)) c c' *
        (Circle.exp (q * ν k c) : ℂ) * starRingEnd ℂ (Circle.exp (q * ν k c')) - 1‖ ≤
      2 * (|q| * torusDist c c' * (θ₀ + θ₁)) := by
  have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
  have hθ01 : 0 ≤ θ₀ + θ₁ := add_nonneg hθ₀ hθ₁
  have hpath : ∀ w ∈ contourFamily (torusOffset c c'), ∀ l ∈ pathLinks (Pi.single · 1) c w,
      ‖A (LatticeLink.equivCubicalCell l) -
        (gradient (Pi.single · (1 : ZMod N)) (ν k) l : ℂ)‖ ≤ θ₀ + θ₁ := by
    intro w hw l hl
    have hlen := LatticeGauge.Multiscale.torusDist_le_of_mem_pathLinks hl
    rw [length_of_mem_contourFamily hw, cast_sum_natAbs_torusOffset] at hlen
    have htri := torusDist_triangle l.site c c₀
    rw [torusDist_comm l.site c, torusDist_comm c c₀] at htri
    have href := hA₀ k l.site l.dir ⟨c₀, by linarith only [htri, hlen, hnear], hk⟩
    rw [hp] at href
    have hg : ((gradient (Pi.single · (1 : ZMod N)) (ν k) l : ℝ) : ℂ) =
        ((ν k (l.site + Pi.single l.dir 1) - ν k l.site : ℝ) : ℂ) := rfl
    rw [hg, LatticeLink.equivCubicalCell_apply]
    calc ‖A (linkEquiv (l.site, l.dir)) -
          ((ν k (l.site + Pi.single l.dir 1) - ν k l.site : ℝ) : ℂ)‖
        = ‖(A (linkEquiv (l.site, l.dir)) - A₀ (linkEquiv (l.site, l.dir))) +
            ((A₀ (linkEquiv (l.site, l.dir)) -
              (ν k (l.site + Pi.single l.dir 1) - ν k l.site) : ℝ) : ℂ)‖ := by
          push_cast
          ring_nf
      _ ≤ θ₁ + θ₀ := (norm_add_le _ _).trans (add_le_add (hA _) (by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact href))
      _ = θ₀ + θ₁ := add_comm _ _
  exact norm_pairTransport_mul_circleExp_sub_one_le q (ν k) hθ01 hpath
    (le_of_eq (cast_sum_natAbs_torusOffset c c')) (le_of_eq_of_le (by ring) hqs)

/-- **The source's pair phases satisfy the carrier's Hölder-phase hypothesis** (the phase premise
of the short-pair clause of `WeakenedHolderGaugeBounds` at `U = U_A`, QED3.tex 31a47c5
l.7130–7134). Suppose the real reference `A₀` is within `θ₀` of the local gauge `dν_k` on the links
within `3 L ℓ₁` of the enlarged cube `k`, the complex connection `A` is within `θ₁` of `A₀`, and
`3 |q| ℓ₁ (θ₀ + θ₁) ≤ 1` (`transport_hypotheses_le`). Let `c, c'` be at sup distance at most `ℓ₁`
(FBM1's short pairs, l.7131–7137), with `c` over the enlarged cube. Then the gauged transport
`U_A(c, c') e^{iqν_k(c)} e^{-iqν_k(c')}` is within `θ d_X^α` of one at `θ = 6 |q| ℓ₁ (θ₀ + θ₁)`,
`d_X = max(d_∞, 1)/ℓ₁` (l.6781). Here `U_A` is `pairTransport`: `exp(iqτA)` with `τA` the mean of
the six coordinate-order path sums (of `ℓ¹` length `d ≤ 3 d_∞`) and `q = e_k η_k`
(`norm_pairTransport_mul_circleExp_sub_one_le_of_near`, `div_le_rpow_max_div`). -/
theorem norm_pairTransport_mul_circleExp_sub_one_le_holderScale {N K sc L ℓ₁ : ℕ} [NeZero N]
    [NeZero L] [NeZero ℓ₁] {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {A₀ : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ}
    {ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → ℝ} {θ₀ θ₁ q α : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hA₀ : ∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧
        x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    {A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ} (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁)
    (hqs : 3 * (|q| * (ℓ₁ * (θ₀ + θ₁))) ≤ 1) (hα : α ≤ 1) {c c' : Fin 3 → ZMod N}
    (hd : ZMod.torusSupDist c c' ≤ ℓ₁) {k : Fin 3 → ZMod K}
    (hk : c ∈ cubeSites sc K (cubeNeighbours k)) :
    ‖pairTransport q (fun l ↦ A (LatticeLink.equivCubicalCell l)) c c' *
        (Circle.exp (q * ν k c) : ℂ) * starRingEnd ℂ (Circle.exp (q * ν k c')) - 1‖ ≤
      6 * |q| * (ℓ₁ * (θ₀ + θ₁)) * (max (ZMod.torusSupDist c c' : ℝ) 1 / ℓ₁) ^ α := by
  have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
  have hθ01 : 0 ≤ θ₀ + θ₁ := add_nonneg hθ₀ hθ₁
  have hℓ₁ : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ₁)
  have hd' : (ZMod.torusSupDist c c' : ℝ) ≤ ℓ₁ := by exact_mod_cast hd
  have h3 : torusDist c c' ≤ 3 * (ZMod.torusSupDist c c' : ℝ) := by
    have h := OddCover.torusDist_le_card_mul_torusSupDist c c'
    rwa [Fintype.card_fin, Nat.cast_ofNat] at h
  have h3ℓ : torusDist c c' ≤ 3 * ℓ₁ := by linarith only [h3, hd']
  have hLℓ : (3 : ℝ) * ℓ₁ ≤ 3 * (L * ℓ₁) := by
    have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    nlinarith
  have hqd : |q| * (torusDist c c' * (θ₀ + θ₁)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3ℓ hθ01) (abs_nonneg q)
    nlinarith only [h1, hqs]
  have hpt := norm_pairTransport_mul_circleExp_sub_one_le_of_near hp hθ₀ hA₀ hA hk
    (c := c) (c' := c') (by rw [torusDist_self, zero_add]; linarith only [h3ℓ, hLℓ]) hqd
  refine hpt.trans ?_
  have hℓ0 : (ℓ₁ : ℝ) ≠ 0 := by positivity
  have hq0 : 0 ≤ |q| * (θ₀ + θ₁) := by positivity
  calc 2 * (|q| * torusDist c c' * (θ₀ + θ₁))
      ≤ 2 * (|q| * (3 * (ZMod.torusSupDist c c' : ℝ)) * (θ₀ + θ₁)) := by
        nlinarith only [mul_le_mul_of_nonneg_left h3 hq0]
    _ = 6 * |q| * (ℓ₁ * (θ₀ + θ₁)) * ((ZMod.torusSupDist c c' : ℝ) / ℓ₁) := by
        field_simp
        ring
    _ ≤ 6 * |q| * (ℓ₁ * (θ₀ + θ₁)) * (max (ZMod.torusSupDist c c' : ℝ) 1 / ℓ₁) ^ α :=
      mul_le_mul_of_nonneg_left (div_le_rpow_max_div hℓ₁ hd' hα) (by positivity)

/-- **The rows of `H_k^#` in the source frame** (reduction of NLM1 §5.3 `|H_k^#|_{1,∞} ≤ 4 C_w`,
QED3.tex 31a47c5 l.11791, to `WeakenedHolderGaugeBounds`, NOT the source statement: the constant is
`4 ρ_c C_w` with the carrier's `C_w` below, not eq:rgcov-top-constants). The Hölder legs are the
source's: the pairs `x ≠ x'` with `|c - c'|_∞ ≤ s_c` (`HolderPair`, `d_X ≤ M`, l.8563), the
weight `d_X^α` with `d_X = max(|c - c'|_∞, η_k)` (l.6781, 8563; `η_k = 1/ℓ₁`, the sup distance
`ZMod.torusSupDist`) and the phases `U_B` (`pairTransport`). At constants `(ϑ, C, C_V, C_C)` with
`WeakenedHolderGaugeBounds`, its data and smallness conditions at a transported phase map `τ`
(centres `ctr`, length `Λ`), `3 |q| ℓ₁ (θ₀ + θ₁) ≤ 1` (short pairs) and `|q| 3 s_c θ₁ ≤ 1` (long
pairs), the reference `A₀` within `θ₀` of `dν_k` on the links based within `3 L ℓ₁` of the enlarged
cube of `k`, and a link field `B` within `θ₁` of `A₀`: for fine and coarse phase maps `τ_f`, `τ_c`
with `τ = τ_f + τ_c ∘ β₁` (`AffineSignedPerm.coarseTransportMap_frame_conditions`), `τ_c` real on
real connections and of length `Λ_c`, the rows of `H^#(s'', B)` (the transposed evaluation matrix;
`H` at the fine phases `e^{iqτ_f B}` and the coarse phases `R_B = e^{iqτ_c B}`) are at most
`4 ρ_c C_w`, `ρ_c = e^{|q| Λ_c θ₁}`,
`C_w = |a b'| e^{|q| Λ θ₁} r^{K_c} (2⁶ + 32 (2 + 4 |q| ℓ₁ (θ₀ + θ₁) + π)) C ℓ₁`.
`H(B) = Ĥ(B) R_B` with `Ĥ` at `e^{iqτ B}` and coarse phases `1` (`weakenedMeanField_coarsePhase`),
`|R_B| ≤ ρ_c` (`sum_norm_transpose_evalMatrix_mul_diagonal_le`), and the rows of `Ĥ^#` are at most
`4 C_w`, split as the source splits them at `d_X ≥ 1` (l.11804–11806): the ordinary rows are at
most `B_H = 2⁶ |a b'| e^{|q| Λ θ₁} r^{K_c} C ℓ₁ ≤ C_w`; a short pair (`d_X < 1`) has rows at most
`B_δ = |a b'| e^{|q| Λ θ₁} 32 r^{K_c} (2 + 2θ + 3π) C ℓ₁ ≤ 4 C_w`, the short-pair clause of
`WeakenedHolderGaugeBounds` at the source's short pairs and phases `U_B`
(`norm_pairTransport_mul_circleExp_sub_one_le_holderScale`, `θ = 6 |q| ℓ₁ (θ₀ + θ₁) ≤ 2`); a long
pair has `1 ≤ d_X^α` and
`|U_B| ≤ e^{|q| 3 s_c θ₁} ≤ 3`, so its Hölder row is at most `4 B_H`. With the same constants so
are the rows of `H̄^#(s'', B)` (`H̄ = 𝖢⁻¹ H(-B) 𝖢`, phases `U_{-B}`) for every `𝖢 = V`,
`𝖢⁻¹ = V'` with rows of norm at most one. At `τ_c = 0`, `Λ_c = 0` (`τ_f = τ`) it is the bound
`4 C_w` of the transported rows. -/
theorem sum_norm_evalMatrix_weakenedMeanField_le {B B₁ Bc : Type*} [DecidableEq B]
    [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] {L : ℕ} [NeZero L] {b κ α ϑ C CV CC : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC) :
      ∀ (N : ℕ) [NeZero N] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ π : B₁ → Bc, (∀ ψ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
          blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod N) ×
            SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
        ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
        (ctr : (Fin 3 → ZMod N) → Fin 3 → ZMod N) (Λ : ℝ), 1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
          p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (β₁ v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) j (ε : ℝ), (∀ c, ‖A c‖ ≤ ε) →
        ‖τc A j‖ ≤ Λc * ε) →
      ∀ (A₀ : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ)
        (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      2 * |q| * (Λ * θ₁) ≤ 1 →
      ∀ e₀ : ℝ, (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) → |a * b'| ≤ e₀ →
      CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 →
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
          (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ 5 * r ^ Kc * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
          4 * e₀ * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2 →
      3 * (|q| * (ℓ₁ * (θ₀ + θ₁))) ≤ 1 → |q| * (3 * sc * θ₁) ≤ 1 →
      ∀ Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ,
      (∀ c, ‖Bl (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁) →
      ∀ s'' : κ' → ℂ, (∀ i, ‖s'' i‖ ≤ r) →
      (∀ i, ∑ j, ‖(evalMatrix
            (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
              (expPhaseC q τc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b'
              (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
              (expPhaseC q τf fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) s'')
            (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
              (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)))ᵀ i j‖ ≤
          4 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc *
            ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))))) ∧
      ∀ V V' : Matrix s s ℂ, (∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) → (∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1) → ∀ i,
      ∑ j, ‖(evalMatrix
          (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
            (expPhaseC q τc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b'
            (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q τf fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) V V' s'')
          (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
            (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
            (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1)))ᵀ i j‖ ≤
        4 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc *
          ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) := by
  unfold WeakenedHolderGaugeBounds at hbd
  intro N _ p hp ℓ₁ _ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy
    hcy hdi hfi hci m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr π hQPQ q τ ctr Λ hΛ
      hctr
    hτd hτr hτb τf τc Λc hfr hτcr hτcb A₀ ν θ₀ θ₁ hθ₀ hA₀ h2 e₀ hey hei h1 hvG hrq hqs hql Bl hBA
    s'' hs''
  classical
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  suffices key : ∀ q₁ : ℝ, |q₁| = |q| → ∀ i,
        ∑ j, ‖(evalMatrix
            (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
              (expPhaseC q₁ τc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b'
              (expLinkC q₁ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
              (expPhaseC q₁ τf fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) s'')
            (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
              (fun x ↦ pairTransport q₁ Bl x.1.1.1 x.1.2.1)))ᵀ i j‖ ≤
          4 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc *
            ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) by
    refine ⟨key q rfl, fun V V' hV hV' i ↦ ?_⟩
    -- the barred rows: `H̄(B) = 𝖢⁻¹ H(-B) 𝖢`, the data of `-B` are those of `B` at charge `-q`
    have hz : ∀ A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ,
        (expLinkC q A)⁻¹ = expLinkC (-q) A := fun A ↦ by
      rw [← expLinkC_neg]
      funext l
      simp only [expLinkC, Pi.neg_apply]
      push_cast
      ring_nf
    have hψ : ∀ A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ,
        (expPhaseC q τf A)⁻¹ = expPhaseC (-q) τf A := fun A ↦ by
      funext v
      ext
      simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, coe_expPhaseC, ← Complex.exp_neg]
      push_cast
      ring_nf
    have hψc : ∀ A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ,
        (expPhaseC q τc A)⁻¹ = expPhaseC (-q) τc A := fun A ↦ by
      funext v
      ext
      simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, coe_expPhaseC, ← Complex.exp_neg]
      push_cast
      ring_nf
    simpa only [barWeakenedMeanField, hψc, hz, hψ, pairTransport_neg] using
      sum_norm_evalMatrix_one_kronecker_conj_le hV hV' (key (-q) (abs_neg q)) i
  intro q hq i
  rw [← hq] at h1 h2 hvG hrq hqs hql ⊢
  -- the source family is the transported one in the frame `R_B` (rs104 (20)), `|R_B| ≤ ρ_c`
  have hφ : ∀ A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ,
      (fun v ↦ expPhaseC q τf A v * expPhaseC q τc A (β₁ v.1)) = expPhaseC q τ A := fun A ↦ by
    funext v
    ext
    simp only [Units.val_mul, coe_expPhaseC, hfr, mul_add, Complex.exp_add]
  rw [weakenedMeanField_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ X' π _ a b' _ _ hp s'',
    hφ (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))]
  refine le_trans (sum_norm_transpose_evalMatrix_mul_diagonal_le _ _
    (d := fun e : B₁ × s ↦
      (expPhaseC q τc (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) e.1 : ℂ))
    (fun e ↦ (norm_expPhaseC_le_and_norm_inv_le q τc (A₀ := A₀) (hτcr A₀)
      (fun j ↦ by rw [← Pi.sub_apply, ← map_sub]; exact hτcb _ j θ₁ hBA) e.1).1) i)
    (le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (mul_left_comm _ _ _))
  have hlast : (Fin.last (2 + 1) : Fin (2 + 1 + 1)) = Fin.last 3 := rfl
  have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hBA (linkEquiv (0, 0)))
  have hℓ₁ : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ₁)
  have hLℓ : (ℓ₁ : ℝ) ≤ 3 * (L * ℓ₁) := by
    have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    nlinarith
  -- the reference on the links of the blocks meeting the enlarged cubes
  have hA₀β : ∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀ :=
    fun k x μ ⟨x', hx, hx'⟩ ↦ hA₀ k x μ ⟨x', (torusDist_le_of_block_eq hp hβ hx.symm).trans_eq
      (by push_cast; ring), hx'⟩
  obtain ⟨hrows, -⟩ := hbd N p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy
    hdi hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd
      hτr hτb
    A₀ ν θ₀ θ₁ hθ₀ hA₀β h1 h2 e₀ hey hei (le_of_eq_of_le (by rw [hlast]; norm_num) hvG)
    (le_of_eq_of_le (by rw [hlast]; norm_num) hrq) (fun _ _ ↦ 0) 0
    (fun x x' ↦ by rw [mul_zero, add_zero]; exact sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (fun _ _ _ ↦ by norm_num) 0 (fun _ _ _ ↦ le_rfl)
  obtain ⟨hord, -, hhol⟩ := hrows _ hBA
  set Cw := |a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc * ((2 ^ 6 +
    32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)) with hCw
  have hP : 0 ≤ |a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc := by
    have := zero_le_one.trans hr
    positivity
  have hθ01 : 0 ≤ θ₀ + θ₁ := add_nonneg hθ₀ hθ₁
  have hX : 0 ≤ 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi) := by
    have := mul_nonneg (abs_nonneg q) (mul_nonneg (Nat.cast_nonneg ℓ₁) hθ01)
    nlinarith [Real.pi_pos]
  have hlink : ∀ l : LatticeLink (Fin 3 → ZMod N) (Fin 3),
      ‖Bl l - A₀ (linkEquiv (l.site, l.dir))‖ ≤ θ₁ := fun l ↦ by
    have h := hBA (LatticeLink.equivCubicalCell l)
    rwa [Equiv.symm_apply_apply, LatticeLink.equivCubicalCell_apply] at h
  set H := weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b'
    (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
    (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) s'' with hH
  have hrow : ∀ ix, ∑ j, ‖H ix j‖ ≤ Cw := fun ix ↦ by
    refine (hord s'' hs'' ix).trans ?_
    calc |a * b'| * (Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ Kc * (C * ℓ₁)))
        = |a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc * (2 ^ 6 * (C * ℓ₁)) := by ring
      _ ≤ Cw := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hX) (by positivity)) hP
  have hCw0 : 0 ≤ Cw :=
    mul_nonneg hP (mul_nonneg (add_nonneg (by norm_num) hX) (mul_nonneg hC (Nat.cast_nonneg _)))
  -- the source's short pairs `d_X < 1`: FBM1's Hölder clause at the source's short pairs
  have hshort : ∀ x : HolderPair N sc × s, ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 < ℓ₁ →
      ∑ j, ‖(holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1) * H) x j‖ ≤ 4 * Cw := fun x hx ↦ by
    have hθ6 : 0 ≤ 6 * |q| * (ℓ₁ * (θ₀ + θ₁)) := by positivity
    have hh := hhol {y : HolderPair N sc // ZMod.torusSupDist y.1.1.1 y.1.2.1 ≤ ℓ₁}
      (fun y ↦ y.1.1.1) (fun y ↦ y.1.1.2) (fun y ↦ y.2)
      (fun y ↦ pairTransport q (fun l ↦ Bl (LatticeLink.equivCubicalCell.symm
        (LatticeLink.equivCubicalCell l))) y.1.1.1.1 y.1.1.2.1)
      (6 * |q| * (ℓ₁ * (θ₀ + θ₁))).toNNReal
      (fun k y hk _ ↦ by
        rw [Real.coe_toNNReal _ hθ6]
        exact norm_pairTransport_mul_circleExp_sub_one_le_holderScale hp hθ₀ hA₀
          (A := fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) hBA hqs hα1.le y.2 hk)
      s'' hs'' (⟨x.1, hx.le⟩, x.2)
    have hBl : (fun l ↦ Bl (LatticeLink.equivCubicalCell.symm (LatticeLink.equivCubicalCell l))) =
        Bl := funext fun l ↦ by rw [Equiv.symm_apply_apply]
    rw [hBl, Real.coe_toNNReal _ hθ6] at hh
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by
      rw [holderQuotient_mul_apply, holderQuotient_mul_apply])) (hh.trans ?_)
    have hx0 : 0 ≤ |q| * (ℓ₁ * (θ₀ + θ₁)) := by positivity
    have hPY : 0 ≤ |a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc * (C * ℓ₁) :=
      mul_nonneg hP (by positivity)
    calc _ = |a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc * (C * ℓ₁) *
          (64 + 384 * (|q| * (ℓ₁ * (θ₀ + θ₁))) + 96 * Real.pi) := by ring
      _ ≤ |a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc * (C * ℓ₁) *
          (512 + 512 * (|q| * (ℓ₁ * (θ₀ + θ₁))) + 128 * Real.pi) :=
        mul_le_mul_of_nonneg_left (by linarith only [hx0, Real.pi_pos]) hPY
      _ = 4 * Cw := by rw [hCw]; ring
  -- the source's long pairs `d_X ≥ 1`: `1 ≤ d_X^α` and `|U_B| ≤ e^{|q| 3 s_c θ₁} ≤ 3`
  have hlongU : ∀ x : HolderPair N sc, ‖pairTransport q Bl x.1.1.1 x.1.2.1‖ ≤ 3 := fun x ↦ by
    refine norm_pairTransport_le_three hθ₁ (fun l ↦ ?_) x.2.2 (by simpa using hql)
    calc |(Bl l).im| = |(Bl l - A₀ (linkEquiv (l.site, l.dir))).im| := by simp
      _ ≤ ‖Bl l - A₀ (linkEquiv (l.site, l.dir))‖ := Complex.abs_im_le_norm _
      _ ≤ θ₁ := hlink l
  have hlong : ∀ x : HolderPair N sc × s, ℓ₁ ≤ ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 →
      ∑ j, ‖(holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1) * H) x j‖ ≤ 4 * Cw := fun x hx ↦ by
    have hxℓ : (ℓ₁ : ℝ) ≤ ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 := by exact_mod_cast hx
    have hD : 1 ≤ (max (ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 : ℝ) 1 / ℓ₁) ^ α :=
      Real.one_le_rpow ((one_le_div (by positivity)).2 (hxℓ.trans (le_max_left _ _))) hα0
    have h := sum_norm_holderQuotient_mul_apply_le_of_one_le (s := s)
      (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
      (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1) H x hD (hlongU x.1) hrow
    linarith only [h]
  rcases i with ix | x
  · simpa only [transpose_apply, evalMatrix_apply_inl] using
      (hrow ix).trans (by linarith only [hCw0])
  · simp only [transpose_apply, evalMatrix_holderQuotient_apply_inr]
    rcases le_or_gt ℓ₁ (ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1) with hx | hx
    · exact hlong x hx
    · exact hshort x hx

/-- **Reduction of NLM1's bound on `J_k^#`** (three dimensions, §5.3), in the source frame (NOT the
source statement: the carrier's `ℓ¹`-weighted row norms and the existential constants
`(ϑ, C, C_V, C_C)` of `WeakenedHolderGaugeBounds`, uncalibrated to `N_γ` and the printed `a'`,
Divergences DEF-W111-SCALE (13)): at constants
`(ϑ, C, C_V, C_C)` with `WeakenedHolderGaugeBounds` (ordinary and Hölder rows;
`exists_weakenedFamiliesC_holder_spec_of_gauge` gives one such set for all of NLM1's families),
its data and smallness conditions at a transported phase map `τ` (centres `ctr`, length `Λ`),
`3 |q| ℓ₁ (θ₀ + θ₁) ≤ 1` (short pairs) and `|q| 3 s_c θ₁ ≤ 1` (long pairs), the reference `A₀`
within `θ₀` of `dν_k` on the links based within `3 L ℓ₁` of the enlarged cube of `k`, and a contour
`t ↦ B t` holomorphic on `|t| < r₁`, `1 < r₁`, within `θ₁` of `A₀`: for fine and coarse phase
maps `τ_f`, `τ_c` with `τ = τ_f + τ_c ∘ β₁` (the source's `τ_{k+1} = τ_k + τ(z', z)`,
`AffineSignedPerm.coarseTransportMap_frame_conditions`), `τ_c` real on real connections and of
length `Λ_c`, the rows of `H^#(s'', B 1) - H^#(s'', B 0)` (the transposed evaluation matrices;
`H` the weakened mean field at the fine phases `e^{iqτ_f B t}` and the coarse phases
`e^{iqτ_c B t}`; ordinary legs and the source's Hölder legs: pairs `d_X ≤ M`, weights `d_X^α`,
`d_X = max(|c - c'|_∞, η_k)`, phases `U_{B t}`) are at most `16 ρ_c C_w e^{3/4 - 9ε/2}`,
`ρ_c = e^{|q| Λ_c θ₁}`,
`C_w = |a b'| e^{|q| Λ θ₁} r^{K_c} (2⁶ + 32 (2 + 4 |q| ℓ₁ (θ₀ + θ₁) + π)) C ℓ₁`; and, with the same
constants ("the barred rows have the same bounds"), so are the rows of
`H̄^#(s'', B 1) - H̄^#(s'', B 0)` (`H̄ = 𝖢⁻¹ H(-B) 𝖢`, phases `U_{-B}`) for every `𝖢 = V`,
`𝖢⁻¹ = V'` with rows of norm at most one. `H(B t) = Ĥ(B t) R_{B t}` with `Ĥ` at `e^{iqτ B t}` and
coarse phases `1` (`weakenedMeanField_coarsePhase`), so the estimate is the Cauchy estimate in the
moving frame `R_{B t} = diag(e^{iqτ_c B t})` (`sum_norm_evalMatrix_mul_diagonal_sub_le`) of the rows
`4 C_w` of `Ĥ^#(B t)` (`sum_norm_evalMatrix_weakenedMeanField_le`); `J ≠ Ĵ R` since
`R_{B 1} ≠ R_{B 0}`. At `τ_c = 0`, `Λ_c = 0` it is the bound at coarse phases `1`. -/
theorem sum_norm_evalMatrix_weakenedMeanField_sub_le {B B₁ Bc : Type*} [DecidableEq B]
    [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] {L : ℕ} [NeZero L] {b κ α ϑ C CV CC : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC) :
      ∀ (N : ℕ) [NeZero N] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ π : B₁ → Bc, (∀ ψ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
          blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod N) ×
            SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
        ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
        (ctr : (Fin 3 → ZMod N) → Fin 3 → ZMod N) (Λ : ℝ), 1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
          p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (β₁ v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) j (ε : ℝ), (∀ c, ‖A c‖ ≤ ε) →
        ‖τc A j‖ ≤ Λc * ε) →
      ∀ (A₀ : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ)
        (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      2 * |q| * (Λ * θ₁) ≤ 1 →
      ∀ e₀ : ℝ, (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) → |a * b'| ≤ e₀ →
      CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 →
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
          (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ 5 * r ^ Kc * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
          4 * e₀ * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2 →
      3 * (|q| * (ℓ₁ * (θ₀ + θ₁))) ≤ 1 → |q| * (3 * sc * θ₁) ≤ 1 →
      ∀ {e ε : ℝ}, 0 < e → 1 < contourRadius₁ e ε →
      ∀ Bt : ℂ → LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ,
      (∀ l, DifferentiableOn ℂ (fun t ↦ Bt t l) (ball 0 (contourRadius₁ e ε))) →
      (∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
        ‖Bt t (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁) →
      ∀ s'' : κ' → ℂ, (∀ i, ‖s'' i‖ ≤ r) →
      (∀ i, ∑ j, ‖(evalMatrix
            (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
              (expPhaseC q τc fun c ↦ Bt 1 (LatticeLink.equivCubicalCell.symm c)) a b'
              (expLinkC q fun c ↦ Bt 1 (LatticeLink.equivCubicalCell.symm c))
              (expPhaseC q τf fun c ↦ Bt 1 (LatticeLink.equivCubicalCell.symm c)) s'')
            (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
              (fun x ↦ pairTransport q (Bt 1) x.1.1.1 x.1.2.1)) -
          evalMatrix
            (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
              (expPhaseC q τc fun c ↦ Bt 0 (LatticeLink.equivCubicalCell.symm c)) a b'
              (expLinkC q fun c ↦ Bt 0 (LatticeLink.equivCubicalCell.symm c))
              (expPhaseC q τf fun c ↦ Bt 0 (LatticeLink.equivCubicalCell.symm c)) s'')
            (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
              (fun x ↦ pairTransport q (Bt 0) x.1.1.1 x.1.2.1)))ᵀ i j‖ ≤
          16 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc *
            ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) *
          e ^ (3 / 4 - 9 * ε / 2)) ∧
      ∀ V V' : Matrix s s ℂ, (∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) → (∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1) → ∀ i,
      ∑ j, ‖(evalMatrix
          (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
            (expPhaseC q τc fun c ↦ Bt 1 (LatticeLink.equivCubicalCell.symm c)) a b'
            (expLinkC q fun c ↦ Bt 1 (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q τf fun c ↦ Bt 1 (LatticeLink.equivCubicalCell.symm c)) V V' s'')
          (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
            (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
            (fun x ↦ pairTransport q (-Bt 1) x.1.1.1 x.1.2.1)) -
        evalMatrix
          (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
            (expPhaseC q τc fun c ↦ Bt 0 (LatticeLink.equivCubicalCell.symm c)) a b'
            (expLinkC q fun c ↦ Bt 0 (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q τf fun c ↦ Bt 0 (LatticeLink.equivCubicalCell.symm c)) V V' s'')
          (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
            (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
            (fun x ↦ pairTransport q (-Bt 0) x.1.1.1 x.1.2.1)))ᵀ i j‖ ≤
        16 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc *
          ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) *
          e ^ (3 / 4 - 9 * ε / 2) := by
  unfold WeakenedHolderGaugeBounds at hbd
  intro N _ p hp ℓ₁ _ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy
    hcy hdi hfi hci m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr π hQPQ q τ ctr Λ hΛ
      hctr
    hτd hτr hτb τf τc Λc hfr hτcr hτcb A₀ ν θ₀ θ₁ hθ₀ hA₀ h2 e₀ hey hei h1 hvG hrq hqs hql e ε he
    hr₁ Bt hBd hBA s'' hs''
  classical
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  suffices key : ∀ q₁ : ℝ, |q₁| = |q| → ∀ i,
        ∑ j, ‖(evalMatrix
            (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
              (expPhaseC q₁ τc fun c ↦ Bt 1 (LatticeLink.equivCubicalCell.symm c)) a b'
              (expLinkC q₁ fun c ↦ Bt 1 (LatticeLink.equivCubicalCell.symm c))
              (expPhaseC q₁ τf fun c ↦ Bt 1 (LatticeLink.equivCubicalCell.symm c)) s'')
            (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
              (fun x ↦ pairTransport q₁ (Bt 1) x.1.1.1 x.1.2.1)) -
          evalMatrix
            (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
              (expPhaseC q₁ τc fun c ↦ Bt 0 (LatticeLink.equivCubicalCell.symm c)) a b'
              (expLinkC q₁ fun c ↦ Bt 0 (LatticeLink.equivCubicalCell.symm c))
              (expPhaseC q₁ τf fun c ↦ Bt 0 (LatticeLink.equivCubicalCell.symm c)) s'')
            (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
              (fun x ↦ pairTransport q₁ (Bt 0) x.1.1.1 x.1.2.1)))ᵀ i j‖ ≤
          16 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc *
            ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) *
          e ^ (3 / 4 - 9 * ε / 2) by
    refine ⟨key q rfl, fun V V' hV hV' i ↦ ?_⟩
    -- the barred rows: `H̄(B) = 𝖢⁻¹ H(-B) 𝖢`, the data of `-B` are those of `B` at charge `-q`
    have hz : ∀ A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ,
        (expLinkC q A)⁻¹ = expLinkC (-q) A := fun A ↦ by
      rw [← expLinkC_neg]
      funext l
      simp only [expLinkC, Pi.neg_apply]
      push_cast
      ring_nf
    have hψ : ∀ A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ,
        (expPhaseC q τf A)⁻¹ = expPhaseC (-q) τf A := fun A ↦ by
      funext v
      ext
      simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, coe_expPhaseC, ← Complex.exp_neg]
      push_cast
      ring_nf
    have hψc : ∀ A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ,
        (expPhaseC q τc A)⁻¹ = expPhaseC (-q) τc A := fun A ↦ by
      funext v
      ext
      simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, coe_expPhaseC, ← Complex.exp_neg]
      push_cast
      ring_nf
    simpa only [barWeakenedMeanField, hψc, hz, hψ, pairTransport_neg] using
      sum_norm_evalMatrix_one_kronecker_conj_sub_le hV hV' (key (-q) (abs_neg q)) i
  intro q hq i
  rw [← hq] at h1 h2 hvG hrq hqs hql ⊢
  have hlast : (Fin.last (2 + 1) : Fin (2 + 1 + 1)) = Fin.last 3 := rfl
  -- the reference on the links of the blocks meeting the enlarged cubes
  have hA₀β : ∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀ :=
    fun k x μ ⟨x', hx, hx'⟩ ↦ hA₀ k x μ ⟨x', (torusDist_le_of_block_eq hp hβ hx.symm).trans_eq
      (by push_cast; ring), hx'⟩
  obtain ⟨-, hholo⟩ := hbd N p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi
    hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd hτr
      hτb A₀ ν θ₀
    θ₁ hθ₀ hA₀β h1 h2 e₀ hey hei (le_of_eq_of_le (by rw [hlast]; norm_num) hvG)
    (le_of_eq_of_le (by rw [hlast]; norm_num) hrq) (fun _ _ ↦ 0) 0
    (fun x x' ↦ by rw [mul_zero, add_zero]; exact sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (fun _ _ _ ↦ by norm_num) 0 (fun _ _ _ ↦ le_rfl)
  -- the source family is the transported one in the moving frame `R_{B t}` (rs104 (20))
  have hφ : ∀ A : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ,
      (fun v ↦ expPhaseC q τf A v * expPhaseC q τc A (β₁ v.1)) = expPhaseC q τ A := fun A ↦ by
    funext v
    ext
    simp only [Units.val_mul, coe_expPhaseC, hfr, mul_add, Complex.exp_add]
  have hH : ∀ t : ℂ, weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
        (expPhaseC q τc fun c ↦ Bt t (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ Bt t (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τf fun c ↦ Bt t (LatticeLink.equivCubicalCell.symm c)) s'' =
      weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b'
          (expLinkC q fun c ↦ Bt t (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q τ fun c ↦ Bt t (LatticeLink.equivCubicalCell.symm c)) s'' *
        diagonal (fun e : B₁ × s ↦
          (expPhaseC q τc (fun c ↦ Bt t (LatticeLink.equivCubicalCell.symm c)) e.1 : ℂ)) :=
    fun t ↦ by
      rw [← hφ]
      exact weakenedMeanField_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ X' π _ a b' _ _ hp s''
  rw [hH 1, hH 0]
  refine sum_norm_evalMatrix_mul_diagonal_sub_le
    (H := fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b'
      (expLinkC q fun c ↦ Bt t (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ Bt t (LatticeLink.equivCubicalCell.symm c)) s'')
    (δ := fun t ↦ holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
      (fun x ↦ pairTransport q (Bt t) x.1.1.1 x.1.2.1))
    (d := fun t e ↦ (expPhaseC q τc (fun c ↦ Bt t (LatticeLink.equivCubicalCell.symm c)) e.1 : ℂ))
    he hr₁ (Real.exp_pos _).le (fun i j ↦ ?_) (fun j ↦ ?_) (fun t ht i ↦ ?_) (fun t ht j ↦ ?_) i
  · -- the transported rows are holomorphic
    exact differentiableOn_evalMatrix_holderQuotient_apply
      (U := fun t (x : HolderPair N sc) ↦ pairTransport q (Bt t) x.1.1.1 x.1.2.1) (fun x ↦ by
        have h := (differentiable_pairTransport q x.1.1.1 x.1.2.1).comp_differentiableOn
          (differentiableOn_pi.2 hBd)
        exact h)
      (fun ix j ↦ (hholo _ isOpen_ball (fun t c ↦ Bt t (LatticeLink.equivCubicalCell.symm c))
        (fun c ↦ hBd _) hBA).2 s'' ix j) j i
  · -- the moving frame is holomorphic
    exact differentiableOn_coe_expPhaseC_apply q τc (fun c ↦ hBd _) j.1
  · -- `|Ĥ^#(B t)|_{1,∞} ≤ 4 C_w`: the source-frame rows at `τ_f = τ`, `τ_c = 0`
    have hS := (sum_norm_evalMatrix_weakenedMeanField_le γ w ρ hα0 hα1 hC hbd N p hp ℓ₁ β hβt β₁
      hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc
      κ' X' Kc hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb τ 0 0 (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) A₀ ν θ₀ θ₁ hθ₀ hA₀ h2 e₀ hey hei h1 hvG hrq hqs
      hql (Bt t) (hBA t ht) s'' hs'').1 i
    have h1c : ∀ B' : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ,
        expPhaseC q (0 : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ)) B' =
          1 := fun B' ↦ by
      funext v
      ext
      simp [coe_expPhaseC]
    have h0e : Real.exp (|q| * (0 * θ₁)) = 1 := by simp
    simp only [h1c, h0e, one_mul] at hS
    exact hS
  · -- the frame factor `|R_{B t}| ≤ e^{|q| Λ_c θ₁}`
    refine (norm_expPhaseC_le_and_norm_inv_le q τc (A₀ := A₀) (hτcr A₀) (fun j' ↦ ?_) j.1).1
    rw [← Pi.sub_apply, ← map_sub]
    exact hτcb _ j' θ₁ (hBA t ht)

/-- **The charge conjugation of the chamber spinors has rows of norm one**: the witness of the row
hypotheses of the barred part of `sum_norm_evalMatrix_weakenedMeanField_sub_le` for every
`diag(a σ₂, b σ₂)` with `|a| = |b| = 1`, in particular at NLM1's `𝖢 = iγ₂ = diag(iσ₂, -iσ₂)` and
`𝖢⁻¹ = -𝖢` (`chamberChargeConj_spec`). -/
theorem sum_norm_fromBlocks_smul_pauli_one_apply {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (i : Fin 2 ⊕ Fin 2) :
    ∑ j, ‖fromBlocks (a • pauli 1) 0 0 (b • pauli 1) i j‖ = 1 := by
  rcases i with i | i <;> fin_cases i <;>
    simp [Fintype.sum_sum_type, pauli, Fin.sum_univ_two, ha, hb]

end AbelianGauge.Extraction
