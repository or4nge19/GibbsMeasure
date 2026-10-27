/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineGlobalGauge
public import GibbsMeasure.Mathlib.Analysis.Asymptotics.PolynomialExponential
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScale

/-!
# The physical photon background below the terminal charge ceiling

[TP1] proof of Proposition 5.1 (`prop:term-remainder`), its first paragraph: a real coarse field
`A` of mean zero on the terminal torus `(ℤ/J)^ι`, of curvature `|dA| ≤ p`, is gauge equivalent to
a field whose photon minimiser `𝒜⁰ = H_k^{ph} A^g` is small in the physical normalisation,
`‖𝒜⁰‖ ≤ e^{ε v}/2` with `v = -log e` the logarithmic charge, as soon as `J` is at most the
stopping volume `L M v²` and `p` grows at most polynomially in `v`
(`exists_forall_ge_abs_physical_lineLandauMinimizer_le`). This is the potential bound required
by `AffineSignedPerm.exists_constant_contour_terminal_interaction_bounds`; the fine field lives on
the torus `(ℤ/L^k J)^ι` after the relabelling `torusSize_eq` (`linkTransport`).

The bound is `C J^(d+3) p` (`LatticeGauge.Abelian.exists_physical_lineLandauMinimizer_gauge_le`),
polynomial in `v` on the stopping half-line, and the exponential `e^{ε v}` dominates it beyond a
threshold chosen before `k`, `J`, `A` and `p` (`Real.exists_forall_ge_mul_rpow_mul_exp_neg_le`).
[TP1] has the sharper `2 C₀ ℓ_*² p_*`; only the polynomial growth is used.

At the stop (`exists_forall_ge_abs_physical_lineLandauMinimizer_le_stop`) neither ceiling is a
hypothesis: the terminal side `ℓ_* = L^{T+s_*}` satisfies `ℓ_* < L M v_*²`
(`AbelianGauge.stopSide_bounds`, exponent `r = 2`), the curvature ceiling is `p_* = v_*^p`, and
below a charge ceiling `v_K ≥ V` the scale condition of the stop holds
(`AbelianGauge.exists_forall_ge_one_add_three_mul_log_div_pow_lt`) and `v_* ≥ v_K ≥ V`.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), proof of Proposition 5.1.
-/

@[expose] public section

noncomputable section

open Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- The relabelling of the torus side moves no value of a link field. -/
theorem exists_linkTransport_apply_eq {M M' : ℕ} (h : M = M')
    (F : LatticeLink (ι → ZMod M) ι → ℝ) (l' : LatticeLink (ι → ZMod M') ι) :
    ∃ l, linkTransport h F l' = F l := by
  subst h
  exact ⟨l', rfl⟩

variable (ι) in
/-- **The physical photon background below the terminal charge ceiling** ([TP1] proof of
Proposition 5.1): for `ε > 0`, every odd `L`, `M > 0` and every polynomial ceiling `c v^m` of the
curvature, there is `V > 0` such that for `v ≥ V`, every `k`, every `J ≤ L M v²` and every real
field `A` of mean zero on `(ℤ/J)^ι` with `|curl A| ≤ p ≤ c v^m`, a real gauge `λ` gives
`H_k (A - ∇λ) = H_k A - ∇ψ` and the physical background `𝒜⁰ = L^k H_k (A - ∇λ)`, read on
`(ℤ/L^k J)^ι`, satisfies `|𝒜⁰| ≤ e^{ε v}/2`. -/
theorem exists_forall_ge_abs_physical_lineLandauMinimizer_le {ε : ℝ} (hε : 0 < ε) :
    ∀ (L : ℕ) [NeZero L], Odd L → ∀ M : ℝ, 0 < M → ∀ c m : ℝ, 0 ≤ c →
      ∃ V > 0, ∀ v ≥ V, ∀ (k J : ℕ) [NeZero J], (J : ℝ) ≤ L * M * v ^ 2 →
      ∀ (A : LatticeLink (ι → ZMod J) ι → ℝ) (p : ℝ), 0 ≤ p → p ≤ c * v ^ m →
      (∀ P, |curl (Pi.single · 1) A P| ≤ p) → (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) →
      ∃ (lam : (ι → ZMod J) → ℝ) (ψ : (ι → ZMod (torusSize L J k)) → ℝ),
        lineLandauMinimizer L J k (A - gradient (Pi.single · 1) lam) =
          lineLandauMinimizer L J k A - gradient (Pi.single · 1) ψ ∧
        ∀ l, |(L : ℝ) ^ k * linkTransport (torusSize_eq k)
          (lineLandauMinimizer L J k (A - gradient (Pi.single · 1) lam)) l| ≤
            1 / 2 * Real.exp (ε * v) := by
  obtain ⟨C, hC, hphys⟩ := exists_physical_lineLandauMinimizer_gauge_le ι
  intro L _ hL M hM c m hc
  set d : ℕ := Fintype.card ι + 3
  obtain ⟨V, hV, hv⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le (ι := Unit)
    (fun _ ↦ C * ((L : ℝ) * M) ^ d * c) (fun _ ↦ 2 * d + m) (fun _ ↦ ε) (fun _ ↦ 1 / 2)
    (fun _ ↦ hε) (fun _ ↦ by norm_num)
  refine ⟨V, hV, fun v hvV k J _ hJ A p hp0 hpc hcurl hA ↦ ?_⟩
  have hv0 : 0 < v := hV.trans_le hvV
  obtain ⟨lam, ψ, hgauge, hbound⟩ := hphys L hL k J A p hp0 hcurl hA
  refine ⟨lam, ψ, hgauge, fun l' ↦ ?_⟩
  obtain ⟨l, hl⟩ := exists_linkTransport_apply_eq (torusSize_eq k)
    (lineLandauMinimizer L J k (A - gradient (Pi.single · 1) lam)) l'
  have hLk : (0 : ℝ) ≤ (L : ℝ) ^ k := by positivity
  rw [hl, abs_mul, abs_of_nonneg hLk]
  refine (hbound l).trans ?_
  -- the polynomial ceiling
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hpoly : C * (J : ℝ) ^ d * p ≤ C * ((L : ℝ) * M) ^ d * c * v ^ (2 * (d : ℝ) + m) := by
    have h1 : (J : ℝ) ^ d ≤ ((L : ℝ) * M * v ^ 2) ^ d := pow_le_pow_left₀ hJ0 hJ d
    have h2 : ((L : ℝ) * M * v ^ 2) ^ d * (c * v ^ m) =
        ((L : ℝ) * M) ^ d * c * v ^ (2 * (d : ℝ) + m) := by
      rw [Real.rpow_add hv0, mul_pow, ← pow_mul, show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast, mul_comm 2 d]
      ring
    calc C * (J : ℝ) ^ d * p ≤ C * (((L : ℝ) * M * v ^ 2) ^ d * (c * v ^ m)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul h1 hpc hp0 (by positivity)) hC
      _ = _ := by rw [h2]; ring
  have hexp := hv v hvV ()
  have hE : 0 < Real.exp (ε * v) := Real.exp_pos _
  have hkey : C * ((L : ℝ) * M) ^ d * c * v ^ (2 * (d : ℝ) + m) ≤ 1 / 2 * Real.exp (ε * v) := by
    have h3 : C * ((L : ℝ) * M) ^ d * c * v ^ (2 * (d : ℝ) + m) =
        (C * ((L : ℝ) * M) ^ d * c * v ^ (2 * (d : ℝ) + m) * Real.exp (-ε * v)) *
          Real.exp (ε * v) := by
      rw [mul_assoc _ (Real.exp (-ε * v)), ← Real.exp_add, neg_mul, neg_add_cancel,
        Real.exp_zero, mul_one]
    rw [h3]
    exact mul_le_mul_of_nonneg_right hexp hE.le
  exact hpoly.trans hkey

variable (ι) in
/-- **The physical photon background at the stop** ([TP1] proof of Proposition 5.1): for `ε > 0`,
odd `L > 1`, `M = L^m` and curvature exponent `p`, there is `V > 0` such that for every top log
charge `v_K ≥ V` and every torus side `h L^T ≤ h M r_K`, at the stopping depth `s_*` with
`v_* = v̂_{s_*}` and terminal side `ℓ_* = L^{T+s_*}`, every real field `A` of mean zero on
`(ℤ/ℓ_*)^ι` with `|curl A| ≤ p_* = v_*^p` has a real gauge `λ` with
`H_k (A - ∇λ) = H_k A - ∇ψ` and `|L^k H_k (A - ∇λ)| ≤ e^{ε v_*}/2` on `(ℤ/L^k ℓ_*)^ι`. -/
theorem exists_forall_ge_abs_physical_lineLandauMinimizer_le_stop {ε : ℝ} (hε : 0 < ε)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) (m p : ℕ) :
    ∃ V > 0, ∀ vK ≥ V, ∀ T : ℕ, AbelianGauge.depthSizeIndex L m 2 T vK 0 ≤ 0 →
      ∀ (k : ℕ) (A : LatticeLink (ι → ZMod (L ^ (T + AbelianGauge.stopDepth L m 2 T vK))) ι → ℝ),
      (∀ P, |curl (Pi.single · 1) A P| ≤
        AbelianGauge.depthLogCharge L vK (AbelianGauge.stopDepth L m 2 T vK) ^ p) →
      (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) →
      ∃ (lam : (ι → ZMod (L ^ (T + AbelianGauge.stopDepth L m 2 T vK))) → ℝ)
        (ψ : (ι → ZMod (torusSize L (L ^ (T + AbelianGauge.stopDepth L m 2 T vK)) k)) → ℝ),
        lineLandauMinimizer L _ k (A - gradient (Pi.single · 1) lam) =
          lineLandauMinimizer L _ k A - gradient (Pi.single · 1) ψ ∧
        ∀ l, |(L : ℝ) ^ k * linkTransport (torusSize_eq k)
          (lineLandauMinimizer L _ k (A - gradient (Pi.single · 1) lam)) l| ≤
            1 / 2 * Real.exp (ε * AbelianGauge.depthLogCharge L vK
              (AbelianGauge.stopDepth L m 2 T vK)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL1
  obtain ⟨V₁, hV₁, hbg⟩ := exists_forall_ge_abs_physical_lineLandauMinimizer_le ι hε L hL
    ((L : ℝ) ^ m) (by positivity) 1 p zero_le_one
  obtain ⟨V₂, hV₂, hscale⟩ := AbelianGauge.exists_forall_ge_one_add_three_mul_log_div_pow_lt hL1 2
  refine ⟨max V₁ (max V₂ 1), by positivity, fun vK hvK T hT k A hcurl hA ↦ ?_⟩
  have hvK₁ : V₁ ≤ vK := (le_max_left _ _).trans hvK
  have hvK₂ : V₂ ≤ vK := ((le_max_left _ _).trans (le_max_right _ _)).trans hvK
  have hvK1 : 1 ≤ vK := ((le_max_right _ _).trans (le_max_right _ _)).trans hvK
  have hscale' : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ 2 < L :=
    fun v hv ↦ hscale v (hvK₂.trans hv)
  have hv : vK ≤ AbelianGauge.depthLogCharge L vK (AbelianGauge.stopDepth L m 2 T vK) :=
    AbelianGauge.le_depthLogCharge hL1.le _
  have hside := (AbelianGauge.stopSide_bounds hL1 hvK1 hscale' hT).2
  have hJ : ((L ^ (T + AbelianGauge.stopDepth L m 2 T vK) : ℕ) : ℝ) ≤
      L * (L : ℝ) ^ m * AbelianGauge.depthLogCharge L vK (AbelianGauge.stopDepth L m 2 T vK) ^ 2 :=
    by rw [Nat.cast_pow]; exact hside.le
  have hv0 : 0 < AbelianGauge.depthLogCharge L vK (AbelianGauge.stopDepth L m 2 T vK) :=
    zero_lt_one.trans_le (hvK1.trans hv)
  exact hbg _ (hvK₁.trans hv) k _ hJ A _ (by positivity)
    (by rw [one_mul, Real.rpow_natCast]) hcurl hA

end LatticeGauge.Abelian
