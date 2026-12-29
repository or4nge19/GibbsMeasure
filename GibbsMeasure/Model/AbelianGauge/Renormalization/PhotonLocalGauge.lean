/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CalibrationConstants
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGaugeLinear

/-!
# Curvature control in local gauges at the printed constant `C_B`

QED3.tex 31a47c5 prop:photon-curvature-local-regularity (L5874–5966): for every real coarse
field `A` with `|curl A| ≤ p` (arbitrary constant part) and every `M`-cube, the straight-line
minimiser `H A` is, on the enlarged cube `□†` of side `s_d = (2L + 1) M`, a real gradient away
from a field whose three norms are at most `C_B p`, at the printed constant
eq:photon-local-regularity-constant
`C_B = C_P^ph [(s_d + 4) c_bd(γ_P) + (2/γ_P + 62/γ_P²) c_bd(γ_P/2)]` (`photonLocalConst`), under
`s_d ≤ 3ℓ/13` (L5862–5863, implied by `ℓ/(LM)` odd and at least `13`).

* `isLocallyRegular_lineLandauMinimizer_sub_gradient_photonLocalConst`: the proposition for
  kernel constants `(C, γ)`, `0 < γ ≤ 1`, of the three kernels of `H` at the fine side `n`
  (the three kernel bounds of thm:maxwell-block that the proof sums, L5939–5941).
* `isLocallyGaugeRegular_lineLandauMinimizer_photonLocalConst`: the same in the gauge domain
  `IsLocallyGaugeRegular n N M (L M)` (all cubes at once).
* `exists_photonConstants_isLocallyRegular_lineLandauMinimizer_photonLocalConst`: **the source
  statement** at the photon constants `(C_P^ph, γ_P)` of
  `exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation`: one pair serves the kernel
  bounds, the fluctuation clause and `C_B`.

The proof is the source's: the base point is the centre of the cube, the mean `a` of `A` is
removed by the linear potential, `H ∇λ = ∇ν'`, and on `□†` the field is `H A''`, `A'' = A⁰ - ∇λ`
(`LatticeGauge.Abelian.LineLocalGaugeLinear`). An inner link has
`|A''| ≤ 2 d(x, x₀) p ≤ (2D + s_d) p`, `D` the distance from the block of the fine site to the
initial point of the link; a seam link has `|A''| ≤ 2ℓ² p` (the source prints `(3/2)ℓ² p`) at
`D ≥ (ℓ - 1 - s_d)/2`. The scalar steps are `2D e^{-γD} ≤ (2/γ) e^{-γD/2}`
(`two_mul_mul_exp_neg_le`), `ℓ² e^{-5γℓ/26} ≤ 15/γ²` (`sq_mul_exp_neg_five_mul_div_le`),
`e^{γ/4} ≤ 2` (`γ ≤ 1`), so a seam link costs `60/γ² ≤ 62/γ²`, and the initial-point bond sums
`∑_b e^{-g D} ≤ 3(1 + 6/g)³ ≤ c_bd(g)`
(`sum_exp_neg_mul_norm_valMinAbs_link_le_photonBondDecayConst`, L5942–5943).
-/

@[expose] public section

noncomputable section

open Finset

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian

/-! ### Scalar bounds -/

/-- **The linear weight costs half the rate** (QED3.tex 31a47c5 L5944–5947): for `γ > 0`,
`2 D e^{-γD} ≤ (2/γ) e^{-γD/2}`. -/
theorem two_mul_mul_exp_neg_le {γ D : ℝ} (hγ : 0 < γ) :
    2 * D * Real.exp (-(γ * D)) ≤ 2 / γ * Real.exp (-(γ / 2 * D)) := by
  have he := Real.exp_neg_one_lt_half
  have hy := Real.mul_exp_neg_le_exp_neg_one (γ / 2 * D)
  have hsplit : Real.exp (-(γ * D)) = Real.exp (-(γ / 2 * D)) * Real.exp (-(γ / 2 * D)) := by
    rw [← Real.exp_add]
    ring_nf
  have hD' : D * Real.exp (-(γ / 2 * D)) ≤ 1 / γ := by
    rw [le_div_iff₀ hγ]
    nlinarith
  have he0 := (Real.exp_pos (-(γ / 2 * D))).le
  rw [hsplit]
  calc 2 * D * (Real.exp (-(γ / 2 * D)) * Real.exp (-(γ / 2 * D)))
      = 2 * Real.exp (-(γ / 2 * D)) * (D * Real.exp (-(γ / 2 * D))) := by ring
    _ ≤ 2 * Real.exp (-(γ / 2 * D)) * (1 / γ) := by gcongr
    _ = 2 / γ * Real.exp (-(γ / 2 * D)) := by ring

/-- **The seam weight** (QED3.tex 31a47c5 L5952–5953): `N² e^{-5γN/26} ≤ 15/γ²` for `γ > 0`
and `N ≥ 0`. -/
theorem sq_mul_exp_neg_five_mul_div_le {γ N : ℝ} (hγ : 0 < γ) (hN : 0 ≤ N) :
    N ^ 2 * Real.exp (-(5 * γ * N / 26)) ≤ 15 / γ ^ 2 := by
  have hy := Real.mul_exp_neg_le_exp_neg_one (5 * γ * N / 52)
  have he : Real.exp (-1) ≤ 0.372 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  have hy0 : 0 ≤ 5 * γ * N / 52 := by positivity
  have hyt0 : 0 ≤ 5 * γ * N / 52 * Real.exp (-(5 * γ * N / 52)) :=
    mul_nonneg hy0 (Real.exp_pos _).le
  have hsq : (5 * γ * N / 52 * Real.exp (-(5 * γ * N / 52))) ^ 2 ≤ 0.372 ^ 2 :=
    pow_le_pow_left₀ hyt0 (hy.trans he) 2
  have e2 : Real.exp (-(5 * γ * N / 26)) =
      Real.exp (-(5 * γ * N / 52)) * Real.exp (-(5 * γ * N / 52)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [le_div_iff₀ (by positivity), e2]
  calc N ^ 2 * (Real.exp (-(5 * γ * N / 52)) * Real.exp (-(5 * γ * N / 52))) * γ ^ 2
      = (52 / 5) ^ 2 * (5 * γ * N / 52 * Real.exp (-(5 * γ * N / 52))) ^ 2 := by ring
    _ ≤ (52 / 5) ^ 2 * 0.372 ^ 2 := by gcongr
    _ ≤ 15 := by norm_num

/-- **One inner link** (QED3.tex 31a47c5 L5936–5948): if `|b| ≤ 2 a p` with `a ≤ D + R`,
`2R ≤ s`, then `|b| e^{-γD} ≤ p ((s + 4) e^{-γD} + (2/γ) e^{-γD/2})`. -/
theorem abs_mul_exp_neg_le_of_inner {γ p D a R s b : ℝ} (hγ : 0 < γ) (hp : 0 ≤ p)
    (haD : a ≤ D + R) (hRs : 2 * R ≤ s) (hb : |b| ≤ 2 * a * p) :
    |b| * Real.exp (-(γ * D)) ≤
      p * ((s + 4) * Real.exp (-(γ * D)) + 2 / γ * Real.exp (-(γ / 2 * D))) := by
  have hE := (Real.exp_pos (-(γ * D))).le
  have h1 : |b| ≤ (s + 2 * D) * p := hb.trans (mul_le_mul_of_nonneg_right (by linarith) hp)
  have h2 := two_mul_mul_exp_neg_le (D := D) hγ
  calc |b| * Real.exp (-(γ * D)) ≤ (s + 2 * D) * p * Real.exp (-(γ * D)) :=
        mul_le_mul_of_nonneg_right h1 hE
    _ = p * (s * Real.exp (-(γ * D)) + 2 * D * Real.exp (-(γ * D))) := by ring
    _ ≤ p * ((s + 4) * Real.exp (-(γ * D)) + 2 / γ * Real.exp (-(γ / 2 * D))) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hp

/-- **One seam link** (QED3.tex 31a47c5 L5949–5958): if `|b| ≤ 2 N² p` at a link whose initial
point is at distance `a ≥ (N - 1)/2` from the base point, `a ≤ D + R`, `2R ≤ s`, `13 s ≤ 3N` and
`0 < γ ≤ 1`, then `|b| e^{-γD} ≤ (62/γ²) p e^{-γD/2}` (the proof gives `60/γ²`). -/
theorem abs_mul_exp_neg_le_of_seam {γ p D a R s N b : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hp : 0 ≤ p)
    (hN0 : 0 ≤ N) (hNa : N ≤ 2 * a + 1) (haD : a ≤ D + R) (hRs : 2 * R ≤ s)
    (hsN : 13 * s ≤ 3 * N) (hb : |b| ≤ 2 * N ^ 2 * p) :
    |b| * Real.exp (-(γ * D)) ≤ 62 / γ ^ 2 * p * Real.exp (-(γ / 2 * D)) := by
  have h2 : 5 * N / 13 - 1 / 2 ≤ D := by linarith
  have hlow : γ / 2 * D + 5 * γ * N / 26 - γ / 4 ≤ γ * D := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hγ.le]
  have hexp : Real.exp (-(γ * D)) ≤
      Real.exp (-(γ / 2 * D)) * Real.exp (γ / 4) * Real.exp (-(5 * γ * N / 26)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hq : Real.exp (γ / 4) ≤ 2 := by
    have hl : γ / 4 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    calc Real.exp (γ / 4) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hl
      _ = 2 := Real.exp_log (by norm_num)
  have hS := sq_mul_exp_neg_five_mul_div_le hγ hN0
  have hE := (Real.exp_pos (-(γ / 2 * D))).le
  have hX : 0 ≤ p * Real.exp (-(γ / 2 * D)) / γ ^ 2 := by positivity
  calc |b| * Real.exp (-(γ * D)) ≤ 2 * N ^ 2 * p *
        (Real.exp (-(γ / 2 * D)) * Real.exp (γ / 4) * Real.exp (-(5 * γ * N / 26))) :=
        mul_le_mul hb hexp (Real.exp_pos _).le (by positivity)
    _ = 2 * p * Real.exp (-(γ / 2 * D)) * Real.exp (γ / 4) *
        (N ^ 2 * Real.exp (-(5 * γ * N / 26))) := by ring
    _ ≤ 2 * p * Real.exp (-(γ / 2 * D)) * 2 * (15 / γ ^ 2) := by gcongr
    _ = 60 * (p * Real.exp (-(γ / 2 * D)) / γ ^ 2) := by ring
    _ ≤ 62 * (p * Real.exp (-(γ / 2 * D)) / γ ^ 2) := by linarith
    _ = 62 / γ ^ 2 * p * Real.exp (-(γ / 2 * D)) := by ring

/-- **Either kind of link** (QED3.tex 31a47c5 L5936–5958): an inner bound `|b| ≤ 2 a p` or a seam
bound `|b| ≤ 2 N² p` at `N ≤ 2a + 1` gives
`|b| e^{-γD} ≤ p ((s + 4) e^{-γD} + (2/γ + 62/γ²) e^{-γD/2})`. -/
theorem abs_mul_exp_neg_le_photonLocal {γ p D a R s N b : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hp : 0 ≤ p) (hR : 0 ≤ R) (hN0 : 0 ≤ N) (haD : a ≤ D + R) (hRs : 2 * R ≤ s)
    (hsN : 13 * s ≤ 3 * N) (hb : |b| ≤ 2 * a * p ∨ (N ≤ 2 * a + 1 ∧ |b| ≤ 2 * N ^ 2 * p)) :
    |b| * Real.exp (-(γ * D)) ≤
      p * ((s + 4) * Real.exp (-(γ * D)) + (2 / γ + 62 / γ ^ 2) * Real.exp (-(γ / 2 * D))) := by
  have hE := (Real.exp_pos (-(γ * D))).le
  have hE' := (Real.exp_pos (-(γ / 2 * D))).le
  have h62 : 0 ≤ p * (62 / γ ^ 2 * Real.exp (-(γ / 2 * D))) := by positivity
  have hs4 : 0 ≤ p * ((s + 4) * Real.exp (-(γ * D))) :=
    mul_nonneg hp (mul_nonneg (by linarith) hE)
  rcases hb with hb | ⟨hNa, hb⟩
  · refine (abs_mul_exp_neg_le_of_inner hγ hp haD hRs hb).trans (le_of_sub_nonneg ?_)
    have e : p * ((s + 4) * Real.exp (-(γ * D)) + (2 / γ + 62 / γ ^ 2) *
        Real.exp (-(γ / 2 * D))) - p * ((s + 4) * Real.exp (-(γ * D)) + 2 / γ *
        Real.exp (-(γ / 2 * D))) = p * (62 / γ ^ 2 * Real.exp (-(γ / 2 * D))) := by ring
    rw [e]
    exact h62
  · refine (abs_mul_exp_neg_le_of_seam hγ hγ1 hp hN0 hNa haD hRs hsN hb).trans
      (le_of_sub_nonneg ?_)
    have e : p * ((s + 4) * Real.exp (-(γ * D)) + (2 / γ + 62 / γ ^ 2) *
        Real.exp (-(γ / 2 * D))) - 62 / γ ^ 2 * p * Real.exp (-(γ / 2 * D)) =
        p * ((s + 4) * Real.exp (-(γ * D))) + 2 / γ * p * Real.exp (-(γ / 2 * D)) := by ring
    rw [e]
    have : 0 ≤ 2 / γ * p * Real.exp (-(γ / 2 * D)) := by positivity
    linarith

/-! ### Bond sums and the kernel sum -/

/-- **`c_bd(g)` bounds the initial-point bond sum** (QED3.tex 31a47c5 L5942–5943, bond distance
the distance of initial points, L4262–4266): for `g > 0` and every site `u` of a torus `(ℤ/N)³`,
`∑_b e^{-g |u - x_b|_∞} ≤ 3e^{3g}(1 + 6/g)³` (the proof gives `3(1 + 6/g)³`). -/
theorem sum_exp_neg_mul_norm_valMinAbs_link_le_photonBondDecayConst {N : ℕ} [NeZero N]
    (u : Fin 3 → ZMod N) {g : ℝ} (hg : 0 < g) :
    ∑ c : LatticeLink (Fin 3 → ZMod N) (Fin 3),
        Real.exp (-(g * ‖fun σ ↦ (u σ - c.site σ).valMinAbs‖)) ≤ photonBondDecayConst g := by
  have h := sum_exp_neg_mul_norm_valMinAbs_link_le u hg
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  refine h.trans ?_
  unfold photonBondDecayConst
  have h6 : 2 * 3 / g = 6 / g := by ring
  rw [h6]
  have h1 : (1 : ℝ) ≤ Real.exp (3 * g) := Real.one_le_exp (by positivity)
  have h0 : (0 : ℝ) ≤ (1 + 6 / g) ^ 3 := by positivity
  nlinarith

/-- The periodic sup distance obeys the triangle inequality through a third site. -/
theorem norm_valMinAbs_sub_le_norm_add_norm {N : ℕ} {ι : Type*} [Fintype ι]
    (x y z : ι → ZMod N) :
    ‖fun σ ↦ (x σ - z σ).valMinAbs‖ ≤
      ‖fun σ ↦ (y σ - x σ).valMinAbs‖ + ‖fun σ ↦ (y σ - z σ).valMinAbs‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ ↦ ?_
  have h := natAbs_valMinAbs_sub_le_add (x σ) (y σ) (z σ)
  have hn : (x σ - y σ).valMinAbs.natAbs = (y σ - x σ).valMinAbs.natAbs := by
    rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
  rw [hn] at h
  have h' : (((x σ - z σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      (((y σ - x σ).valMinAbs.natAbs : ℕ) : ℝ) + (((y σ - z σ).valMinAbs.natAbs : ℕ) : ℝ) := by
    exact_mod_cast h
  simp only [Nat.cast_natAbs, Int.cast_abs] at h'
  have h1 := norm_le_pi_norm (fun σ ↦ (y σ - x σ).valMinAbs) σ
  have h2 := norm_le_pi_norm (fun σ ↦ (y σ - z σ).valMinAbs) σ
  rw [Int.norm_eq_abs] at h1 h2 ⊢
  linarith

/-- **The kernel sum of the base-point gauge** (QED3.tex 31a47c5 L5939–5962): if every link of
`(ℤ/N)³` carries an inner bound `|B| ≤ 2 a p` or a seam bound `|B| ≤ 2 N² p` with
`N ≤ 2a + 1` (`a` the distance of its initial point to `z₁`), then at every site `u` within `R`
of `z₁`, `2R ≤ s`, `13 s ≤ 3N`, `0 < γ ≤ 1`:
`∑_b |B b| e^{-γ |u - x_b|} ≤ ((s + 4) c_bd(γ) + (2/γ + 62/γ²) c_bd(γ/2)) p`. -/
theorem sum_abs_mul_exp_neg_le_photonLocal {N : ℕ} [NeZero N]
    {B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ} {z₁ u : Fin 3 → ZMod N} {γ p R s : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hp : 0 ≤ p) (hR : 0 ≤ R)
    (hu : ‖fun σ ↦ (u σ - z₁ σ).valMinAbs‖ ≤ R) (hRs : 2 * R ≤ s) (hsN : 13 * s ≤ 3 * N)
    (hB : ∀ c : LatticeLink (Fin 3 → ZMod N) (Fin 3),
      |B c| ≤ 2 * ‖fun σ ↦ (c.site σ - z₁ σ).valMinAbs‖ * p ∨
        ((N : ℝ) ≤ 2 * ‖fun σ ↦ (c.site σ - z₁ σ).valMinAbs‖ + 1 ∧ |B c| ≤ 2 * N ^ 2 * p)) :
    ∑ c, |B c| * Real.exp (-(γ * ‖fun σ ↦ (u σ - c.site σ).valMinAbs‖)) ≤
      ((s + 4) * photonBondDecayConst γ + (2 / γ + 62 / γ ^ 2) * photonBondDecayConst (γ / 2)) *
        p := by
  have hpt : ∀ c : LatticeLink (Fin 3 → ZMod N) (Fin 3),
      |B c| * Real.exp (-(γ * ‖fun σ ↦ (u σ - c.site σ).valMinAbs‖)) ≤
        p * ((s + 4) * Real.exp (-(γ * ‖fun σ ↦ (u σ - c.site σ).valMinAbs‖)) +
          (2 / γ + 62 / γ ^ 2) * Real.exp (-(γ / 2 * ‖fun σ ↦ (u σ - c.site σ).valMinAbs‖))) :=
    fun c ↦ abs_mul_exp_neg_le_photonLocal hγ hγ1 hp hR (Nat.cast_nonneg N)
      ((norm_valMinAbs_sub_le_norm_add_norm c.site u z₁).trans (by linarith)) hRs hsN (hB c)
  have hs : 0 ≤ s + 4 := by linarith
  have hK : 0 ≤ 2 / γ + 62 / γ ^ 2 := by positivity
  refine (sum_le_sum fun c _ ↦ hpt c).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hp
  · exact mul_le_mul_of_nonneg_left
      (sum_exp_neg_mul_norm_valMinAbs_link_le_photonBondDecayConst u hγ) hs
  · exact mul_le_mul_of_nonneg_left
      (sum_exp_neg_mul_norm_valMinAbs_link_le_photonBondDecayConst u (by positivity)) hK

/-- A sum against a kernel bounded by `w E` is at most `w` times the `E`-weighted sum. -/
theorem abs_sum_mul_le_of_abs_le_mul {α : Type*} [Fintype α] {B k E : α → ℝ} {w T : ℝ}
    (hw : 0 ≤ w) (hk : ∀ c, |k c| ≤ w * E c) (hT : ∑ c, |B c| * E c ≤ T) :
    |∑ c, B c * k c| ≤ w * T := by
  calc |∑ c, B c * k c| ≤ ∑ c, |B c| * (w * E c) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hk c) (abs_nonneg _)
    _ = w * ∑ c, |B c| * E c := by rw [mul_sum]; exact sum_congr rfl fun c _ ↦ by ring
    _ ≤ w * T := mul_le_mul_of_nonneg_left hT hw

/-! ### The proposition -/

/-- **prop:photon-curvature-local-regularity at the printed `C_B`** (QED3.tex 31a47c5
L5874–5966, eq:photon-local-regularity-constant L5962–5964), for kernel constants `(C, γ)`,
`0 ≤ C`, `0 < γ ≤ 1`, of the three kernels of `H = lineLandauMinimizer n N 1` at the odd fine side
`n` (`|K_i(y, b)| ≤ C n⁻¹ e^{-γ d}`, `d` the sup distance from the block of `y` to the initial
point of `b`, the third with the Hölder factor `(‖s‖/n)^θ`): for `M ≥ 1` and
`13 (2L + 1) M ≤ 3 N` (`s_d ≤ 3ℓ/13`, L5862–5863), every real coarse field `A` (arbitrary
constant part) with `|curl A| ≤ p` and every block `z₀`, there is a real potential `ν` with the
three norms of `H A - ∇ν` at most `C_B p`, `C_B = photonLocalConst C γ L M`, on the enlarged cube
`□†` of the `M`-cube of `z₀` (`enlargedCube n N M z₀ (L M)`). -/
theorem isLocallyRegular_lineLandauMinimizer_sub_gradient_photonLocalConst {θ C γ : ℝ}
    (hC : 0 ≤ C) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {n N : ℕ} [NeZero n] [NeZero N] (hn : Odd n)
    (hk₀ : ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
      |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
        C * (n : ℝ)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (hk₁ : ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ α : Fin 3),
      |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
            ⟨(y + Pi.single α 1 : Fin 3 → ZMod (n * N)), μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩)| ≤
        C * (n : ℝ)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (hk₂ : ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (s : Fin 3 → ℤ),
      ‖s‖ ≤ n → ∀ μ α : Fin 3,
      |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
            ⟨(y + (fun σ ↦ (s σ : ZMod (n * N))) + Pi.single α 1 :
              Fin 3 → ZMod (n * N)), μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
            ⟨(y + fun σ ↦ (s σ : ZMod (n * N)) : Fin 3 → ZMod (n * N)), μ⟩) -
        (n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
            ⟨(y + Pi.single α 1 : Fin 3 → ZMod (n * N)), μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩)| ≤
        C * (n : ℝ)⁻¹ * (‖s‖ / n) ^ θ *
          Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    {L M : ℕ} (hM : 0 < M) (hN : 13 * ((2 * L + 1) * M) ≤ 3 * N)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ P, |Abelian.curl (Pi.single · 1) A P| ≤ p) (z₀ : Fin 3 → ZMod N) :
    ∃ ν : (Fin 3 → ZMod (n * N)) → ℝ,
      IsLocallyRegular n (enlargedCube n N M z₀ ((L : ℝ) * M)) θ (photonLocalConst C γ L M * p)
        (photonLocalConst C γ L M * p) (photonLocalConst C γ L M * p)
        fun l ↦ ((lineLandauMinimizer n N 1 A l - gradient (Pi.single · 1) ν l : ℝ) : ℂ) := by
  set s : ℝ := (2 * L + 1) * M with hs_def
  set R : ℝ := ((M / 2 : ℕ) : ℝ) + (L : ℝ) * M with hR_def
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hR0 : 0 ≤ R := by positivity
  have hRs : 2 * R ≤ s := by
    have h2 : ((M / 2 : ℕ) : ℝ) * 2 ≤ M := by exact_mod_cast Nat.div_mul_le_self M 2
    rw [hR_def, hs_def]
    nlinarith
  have hsN : 13 * s ≤ 3 * N := by
    rw [hs_def]
    exact_mod_cast hN
  have hs1 : 1 ≤ s := by
    rw [hs_def]
    nlinarith
  have hR2 : 2 * (R + 1) ≤ N := by linarith
  set f : Fin 3 → ℝ := fun μ ↦ (Fintype.card (Fin 3 → ZMod N) : ℝ)⁻¹ * ∑ z, A ⟨z, μ⟩ with hf
  set A₀ : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ := A - fun c ↦ f c.dir with hA₀
  set z₁ := cubeCentre M z₀ with hz₁
  set χ := basePointPotential A₀ z₁ with hχ
  set B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ := A₀ - gradient (Pi.single · 1) χ with hB_def
  have hA : A = (fun c ↦ f c.dir) + B + gradient (Pi.single · 1) χ := by
    rw [hB_def, hA₀]
    abel
  have hcurl : ∀ P, |Abelian.curl (Pi.single · 1) A₀ P| ≤ p := by
    rw [hA₀, map_sub, curl_dirConst, sub_zero]
    exact hp
  have hmean : ∀ μ, ∑ z, A₀ ⟨z, μ⟩ = 0 := fun μ ↦ sum_sub_dirMean_eq_zero A μ
  have hBc : ∀ c : LatticeLink (Fin 3 → ZMod N) (Fin 3),
      |B c| ≤ 2 * ‖fun σ ↦ (c.site σ - z₁ σ).valMinAbs‖ * p ∨
        ((N : ℝ) ≤ 2 * ‖fun σ ↦ (c.site σ - z₁ σ).valMinAbs‖ + 1 ∧ |B c| ≤ 2 * N ^ 2 * p) := by
    intro c
    have hle : ∀ ν, (((torusOffset z₁ c.site ν).natAbs : ℕ) : ℝ) ≤
        ‖fun σ ↦ (c.site σ - z₁ σ).valMinAbs‖ := fun ν ↦ by
      have h := norm_le_pi_norm (fun σ ↦ (c.site σ - z₁ σ).valMinAbs) ν
      rw [Int.norm_eq_abs] at h
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact h
    by_cases hc : 2 * ((c.site c.dir - z₁ c.dir).valMinAbs + 1) ≤ N
    · left
      refine (abs_sub_gradient_basePointPotential_le_sum_natAbs A₀ hp0 hcurl z₁ c.site c.dir
        hc).trans (mul_le_mul_of_nonneg_right ?_ hp0)
      rw [Nat.cast_sum]
      calc ∑ ν ∈ univ.erase c.dir, (((torusOffset z₁ c.site ν).natAbs : ℕ) : ℝ)
          ≤ ∑ _ν ∈ univ.erase c.dir, ‖fun σ ↦ (c.site σ - z₁ σ).valMinAbs‖ :=
            sum_le_sum fun ν _ ↦ hle ν
        _ = 2 * ‖fun σ ↦ (c.site σ - z₁ σ).valMinAbs‖ := by
            rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            norm_num
    · right
      have h := abs_sub_gradient_basePointPotential_le_of_seam_linear A₀ z₁ c.site c.dir hcurl
        hp0 (hmean c.dir) hc
      have hd : ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ) = 2 := by simp
      rw [hd] at h
      refine ⟨?_, h⟩
      have hv := hle c.dir
      rw [Nat.cast_natAbs, Int.cast_abs] at hv
      have hlt : (N : ℤ) ≤ 2 * (c.site c.dir - z₁ c.dir).valMinAbs + 1 := by omega
      have hlt' : (N : ℝ) ≤ 2 * ((c.site c.dir - z₁ c.dir).valMinAbs : ℝ) + 1 := by
        exact_mod_cast hlt
      have := le_abs_self ((c.site c.dir - z₁ c.dir).valMinAbs : ℝ)
      change (N : ℝ) ≤ 2 * ‖fun σ ↦ (c.site σ - z₁ σ).valMinAbs‖ + 1
      have hv' : |((c.site c.dir - z₁ c.dir).valMinAbs : ℝ)| ≤
          ‖fun σ ↦ (c.site σ - z₁ σ).valMinAbs‖ := hv
      linarith
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin 3 → ZMod (n * N)) → ℝ,
      lineLandauMinimizer n N 1 (gradient (Pi.single · 1) χ) = gradient (Pi.single · 1) ψ :=
    exists_lineLandauMinimizer_gradient_eq (L := n) 1 χ
  have hHA : lineLandauMinimizer n N 1 A = lineLandauMinimizer n N 1 (fun c ↦ f c.dir) +
      lineLandauMinimizer n N 1 B + lineLandauMinimizer n N 1 (gradient (Pi.single · 1) χ) := by
    rw [← map_add, ← map_add, ← hA]
  set ν : (Fin 3 → ZMod (n * N)) → ℝ :=
    linearPotential (fun μ ↦ (n : ℝ)⁻¹ * f μ) (torusBlockCenter n N z₁) + ψ with hν
  set G : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ :=
    fun l ↦ lineLandauMinimizer n N 1 A l - gradient (Pi.single · 1) ν l with hGdef
  have hGB : ∀ y ∈ enlargedCube n N M z₀ ((L : ℝ) * M), ∀ μ,
      G ⟨y, μ⟩ =
        (lineLandauMinimizer n N 1 B : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
          ⟨y, μ⟩ := by
    intro y hy μ
    have hy' : y ∈ torusBlockBall n N z₁ R := hy
    have hl := gradient_linearPotential (fun μ ↦ (n : ℝ)⁻¹ * f μ) (torusBlockCenter n N z₁) y μ
      (two_mul_valMinAbs_sub_torusBlockCenter_add_one_le hn hR2 hy' μ)
    have e1 : lineLandauMinimizer n N 1 A
        (⟨y, μ⟩ : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3)) =
        (n : ℝ)⁻¹ * f μ + lineLandauMinimizer n N 1 B ⟨y, μ⟩ +
          gradient (Pi.single · 1) ψ ⟨y, μ⟩ := by
      rw [hHA, hψ, lineLandauMinimizer_dirConst, pow_one]
      rfl
    rw [hGdef]
    dsimp only
    rw [e1, hν, map_add, Pi.add_apply, hl]
    ring
  set T : ℝ := ((s + 4) * photonBondDecayConst γ +
    (2 / γ + 62 / γ ^ 2) * photonBondDecayConst (γ / 2)) * p with hT
  have hK : ∀ y ∈ enlargedCube n N M z₀ ((L : ℝ) * M), ∑ c, |B c| *
      Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - c.site σ).valMinAbs‖)) ≤ T :=
    fun y hy ↦ sum_abs_mul_exp_neg_le_photonLocal hγ hγ1 hp0 hR0 hy hRs hsN hBc
  have hCB : photonLocalConst C γ L M * p = C * T := by
    rw [hT, hs_def]
    unfold photonLocalConst
    ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hnn : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn0.ne'
  have hw : 0 ≤ C * (n : ℝ)⁻¹ := by positivity
  refine ⟨ν, isLocallyRegular_ofReal (G := G) ?_ ?_ ?_⟩
  · intro y hy μ
    rw [hGB y hy μ, linearMap_apply_eq_sum]
    have h := abs_sum_mul_le_of_abs_le_mul (B := B)
      (E := fun c ↦ Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - c.site σ).valMinAbs‖)))
      hw (fun c ↦ hk₀ c.site c.dir y μ) (hK y hy)
    refine (mul_le_mul_of_nonneg_left h hn0.le).trans (le_of_eq ?_)
    calc (n : ℝ) * (C * (n : ℝ)⁻¹ * T) = (n * (n : ℝ)⁻¹) * (C * T) := by ring
      _ = photonLocalConst C γ L M * p := by rw [hnn, hCB, one_mul]
  · intro y hy α hyα μ
    rw [hGB _ hyα μ, hGB y hy μ, mul_sub_linearMap_apply_eq_sum]
    have h := abs_sum_mul_le_of_abs_le_mul (B := B)
      (E := fun c ↦ Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - c.site σ).valMinAbs‖)))
      hw (fun c ↦ hk₁ c.site c.dir y μ α) (hK y hy)
    refine (mul_le_mul_of_nonneg_left h hn0.le).trans (le_of_eq ?_)
    calc (n : ℝ) * (C * (n : ℝ)⁻¹ * T) = (n * (n : ℝ)⁻¹) * (C * T) := by ring
      _ = photonLocalConst C γ L M * p := by rw [hnn, hCB, one_mul]
  · intro y r α μ hr hy hyα hyr hyrα
    rw [hGB _ hyrα μ, hGB _ hyr μ, hGB _ hyα μ, hGB y hy μ, mul_sub_sub_linearMap_apply_eq_sum]
    have hρ : 0 ≤ (‖r‖ / n) ^ θ := by positivity
    have h := abs_sum_mul_le_of_abs_le_mul (B := B)
      (E := fun c ↦ Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - c.site σ).valMinAbs‖)))
      (mul_nonneg hw hρ) (fun c ↦ hk₂ c.site c.dir y r hr μ α) (hK y hy)
    refine (mul_le_mul_of_nonneg_left h hn0.le).trans (le_of_eq ?_)
    calc (n : ℝ) * (C * (n : ℝ)⁻¹ * (‖r‖ / n) ^ θ * T) =
          (n * (n : ℝ)⁻¹) * (C * T) * (‖r‖ / n) ^ θ := by ring
      _ = photonLocalConst C γ L M * p * (‖r‖ / n) ^ θ := by rw [hnn, hCB, one_mul]

/-- **prop:photon-curvature-local-regularity at the printed `C_B`, in the gauge domain**
(QED3.tex 31a47c5 L5874–5966): under the hypotheses of
`isLocallyRegular_lineLandauMinimizer_sub_gradient_photonLocalConst`, `H A` lies in
`IsLocallyGaugeRegular n N M (L M)` with the three bounds `C_B p` (the printed form of
`LatticeGauge.Abelian.exists_isLocallyGaugeRegular_lineLandauMinimizer` at `d = 3`, `R = L M`). -/
theorem isLocallyGaugeRegular_lineLandauMinimizer_photonLocalConst {θ C γ : ℝ}
    (hC : 0 ≤ C) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {n N : ℕ} [NeZero n] [NeZero N] (hn : Odd n)
    (hk₀ : ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
      |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
        C * (n : ℝ)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (hk₁ : ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ α : Fin 3),
      |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
            ⟨(y + Pi.single α 1 : Fin 3 → ZMod (n * N)), μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩)| ≤
        C * (n : ℝ)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (hk₂ : ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (s : Fin 3 → ℤ),
      ‖s‖ ≤ n → ∀ μ α : Fin 3,
      |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
            ⟨(y + (fun σ ↦ (s σ : ZMod (n * N))) + Pi.single α 1 :
              Fin 3 → ZMod (n * N)), μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
            ⟨(y + fun σ ↦ (s σ : ZMod (n * N)) : Fin 3 → ZMod (n * N)), μ⟩) -
        (n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
            ⟨(y + Pi.single α 1 : Fin 3 → ZMod (n * N)), μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩)| ≤
        C * (n : ℝ)⁻¹ * (‖s‖ / n) ^ θ *
          Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    {L M : ℕ} (hM : 0 < M) (hN : 13 * ((2 * L + 1) * M) ≤ 3 * N)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ P, |Abelian.curl (Pi.single · 1) A P| ≤ p) :
    IsLocallyGaugeRegular n N M ((L : ℝ) * M) θ (photonLocalConst C γ L M * p)
      (photonLocalConst C γ L M * p) (photonLocalConst C γ L M * p)
      fun l ↦ (lineLandauMinimizer n N 1 A l : ℂ) := by
  have hCp : 0 ≤ photonLocalConst C γ L M * p :=
    mul_nonneg (photonLocalConst_nonneg hC hγ L (Nat.cast_nonneg M)) hp0
  refine ⟨fun l ↦ (lineLandauMinimizer n N 1 A l : ℂ), 0, by rw [add_zero], fun l ↦ by simp,
    isLocallyRegular_zero hCp hCp hCp, fun z₀ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := isLocallyRegular_lineLandauMinimizer_sub_gradient_photonLocalConst hC hγ hγ1
    hn hk₀ hk₁ hk₂ hM hN A hp0 hp z₀
  refine ⟨ν, ?_⟩
  convert hν using 2 with l
  push_cast
  rfl

/-- **QED3 prop:photon-curvature-local-regularity at the printed `C_B`, at the photon
constants** (QED3.tex 31a47c5 L5874–5966): for `0 ≤ θ < 1`, odd `L` and an orthonormal basis of
the block axial kernel, the photon constants `C_P^ph ≥ 4e²`, `0 < γ_P ≤ 1` of
`exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation` (whose first three clauses
are the kernel bounds this theorem sums) give, for every odd fine side `n`, every `M ≥ 1` with
`13 (2L + 1) M ≤ 3 N`, every real coarse field with `|curl A| ≤ p` and every block `z₀`, a real
`ν` with the three norms of `H A - ∇ν` at most `C_B p` on `□†`,
`C_B = photonLocalConst C_P^ph γ_P L M`. A consumer holding the pair of the fluctuation clause
applies `isLocallyRegular_lineLandauMinimizer_sub_gradient_photonLocalConst` to its first three
clauses, so one pair serves both. -/
theorem exists_photonConstants_isLocallyRegular_lineLandauMinimizer_photonLocalConst {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ C γ : ℝ, 4 * Real.exp 2 ≤ C ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∀ (n N M : ℕ) [NeZero n] [NeZero N], Odd n → 0 < M → 13 * ((2 * L + 1) * M) ≤ 3 * N →
        ∀ (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (p : ℝ), 0 ≤ p →
          (∀ P, |Abelian.curl (Pi.single · 1) A P| ≤ p) → ∀ z₀ : Fin 3 → ZMod N,
          ∃ ν : (Fin 3 → ZMod (n * N)) → ℝ,
            IsLocallyRegular n (enlargedCube n N M z₀ ((L : ℝ) * M)) θ
              (photonLocalConst C γ L M * p) (photonLocalConst C γ L M * p)
              (photonLocalConst C γ L M * p)
              fun l ↦ ((lineLandauMinimizer n N 1 A l - gradient (Pi.single · 1) ν l : ℝ) : ℂ) := by
  obtain ⟨C, γ, hC4, hγ, hγ1, h0, h1, h2, -⟩ :=
    exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation hθ0 hθ1 L hL b
  have hC : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hC4
  exact ⟨C, γ, hC4, hγ, hγ1, fun n N M _ _ hn hM hN A p hp0 hp z₀ ↦
    isLocallyRegular_lineLandauMinimizer_sub_gradient_photonLocalConst hC hγ hγ1 hn
      (h0 n N hn) (h1 n N hn) (h2 n N hn) hM hN A hp0 hp z₀⟩

/-- **`ℓ/(LM)` odd and at least `13` gives `s_d ≤ 3ℓ/13`** (QED3.tex 31a47c5 L5861–5863): if
`L M q = N` with `q ≥ 13` and `L ≥ 1`, then `13 (2L + 1) M ≤ 3 N`. -/
theorem thirteen_mul_le_of_mul_eq {L M q N : ℕ} (hL : 1 ≤ L) (hq : 13 ≤ q) (h : L * M * q = N) :
    13 * ((2 * L + 1) * M) ≤ 3 * N := by
  subst h
  nlinarith [Nat.mul_le_mul_left (L * M) hq, Nat.zero_le M]

end AbelianGauge
