/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceFreeCoeffPeriod
public import GibbsMeasure.Model.AbelianGauge.ReferenceTransfer
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFreeInputCutoff
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowBlockFactor
public import GibbsMeasure.Model.ChamberDirac.SpinLiftResponse

/-!
# The free input of the reference coefficients on the cutoff tori, the three displays

QED3.tex 31a47c5 eq:transfer-free-input (l.19834–19858): on the reference torus `(ℤ/(L ℓ L^N))³`
of the cutoff `N`, at the mesh `η = L^{-N}`, the free mass `m̄` and every lattice placement,
`|c_2| ≤ J e^{-6ε}`, `|c_4| ≤ 16 J² e^{-12ε}` and `|c_4 - 3c_2² - b(f)| ≤ (C_β^fr + 1) e^σ`, with
`J` and `C_β^fr` chosen after the free mass and the probe and before the charge, hence before the
cell period `p = ℓ L^N` ("`C_β^fr` is independent of `e, N, T` and placement", l.19847), and the
threshold after the charge.

* `eventually_exists_abs_referenceFreeCoeff_le_and_four_sub_sub_le`: the three displays for one
  probe, with `b(f) = Re probeFourthResponse`.
* `eventually_exists_abs_referenceFreeCoeff_le_of_probeClass`: the three displays for a probe
  class, in the binder shape of the free-input premise of
  `exists_commonPair_referenceWick_le_of_referenceRemainder`, on the facts of the class (smooth of
  compact support, antisymmetric, `b(f)` the response of [PR1] at `diag(σ, -σ)` on `ℂ⁴`).

## References

* QED3.tex 31a47c5: l.18185–18216, l.19834–19858.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- WEAKER THAN THE PRINT, said first: the one-cell analysis behind the first two displays is
that of the level `K - 1` of the cutoff torus (`a_* = h/L`), not of the reference stop; `b(f)` is
the real part of `probeFourthResponse`; `0 < ε ≤ 1/4`; the probe data `r₀`, `B` are binders with
their bounds. **[QED3] eq:transfer-free-input on the cutoff tori, the three displays** (QED3.tex
31a47c5 l.19834–19858), a THEOREM: for `ρ ∈ (0, 1)`, odd `L ≥ 5` and `0 < ε ≤ 1/4`, eventually in
the block exponent `m`, for every free mass `0 < m̄ ≤ 1` with `h = L^H`, `H = ⌊log_L m̄⁻¹⌋`, and
every smooth antisymmetric probe `β` of compact support vanishing off `‖y‖ ≤ r₀`, with first and
second partial derivatives at most `B > 0`, there are `J, C_fr ≥ 0` and a ceiling `e_fr > 0` such
that for every charge `0 < e ≤ e_fr`, every `v_K = -log(e √h)`, `T_r + 1 = m + i_0`,
`L ℓ = L^{T_r + H}` and every `σ ≤ 1` (the print's `e ≤ e^σ`, l.19856) there is a threshold
`N_fr` such that for every cutoff `N ≥ N_fr` and every lattice placement `ηx` (`η = L^{-N}`), on
the torus `(ℤ/(L ℓ L^N))³` with period `ℓ L^N` and free mass `m̄`: `|c_2| ≤ J e^{-6ε}`,
`|c_4| ≤ 16 J² e^{-12ε}` and `|c_4 - 3c_2² - Re b(f)| ≤ (C_fr + 1) e^σ`, with
`J = (1 + √h C_β)² L^{6ε}`, `C_β = 2 √h (1 + h + 3h²) B` and `C_fr = C e^{2 m̄ r₀} √h`. Proof:
`eventually_exists_chargeCeiling_abs_referenceFreeCoeff_le` for the first two displays;
`exists_forall_period_abs_referenceFreeCoeff_four_sub_sub_le_of_eq_mul_pow` for the third, at the
reference side `R = L ℓ = h M r_K / L` (`M = L^m`, `r_K = L^{i_0}`) and the support box
`[-r₀, r₀]³`; the ceiling `e √h ≤ e^{-(2r₀+1)}` gives `R ≥ v_K ≥ 2r₀ + 1`. BINDER ORDER:
`ρ, L, ε`; eventually `m`; `m̄`; the probe; `J, C_fr`; `e_fr`; `e`; `v_K, T_r, ℓ`; `σ`; `N_fr`;
`N`; `x`. `J` and `C_fr` read `L, ε, ρ, m̄` and the probe only. -/
theorem eventually_exists_abs_referenceFreeCoeff_le_and_four_sub_sub_le {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) :
    ∀ᶠ m in atTop, ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 →
    ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ)
      (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) (r₀ B : ℝ),
      (∀ μ ν, β ν μ = -β μ ν) → 0 ≤ r₀ → (∀ μ ν y, β μ ν y ≠ 0 → ‖y‖ ≤ r₀) → 0 < B →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
    ∃ J Cfr : ℝ, 0 ≤ J ∧ 0 ≤ Cfr ∧ ∃ efr : ℝ, 0 < efr ∧ ∀ e : ℝ, 0 < e → e ≤ efr →
    ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
    ∀ σ : ℝ, σ ≤ 1 → ∃ Nfr : ℕ, ∀ N, Nfr ≤ N → ∀ x : ProbeLattice,
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 2| ≤
        J * e ^ (-6 * ε) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 4| ≤
        16 * J ^ 2 * e ^ (-12 * ε) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 4 -
        3 * referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 2 ^ 2 -
        (probeFourthResponse (AffineSignedPerm.isCliffordFamily_toEuclideanCLM_spinLift
          AffineSignedPerm.isHermitian_fromBlocks_pauli
          (Matrix.fromBlocks_neg_anticomm Matrix.pauli_mul_add_pauli_mul)) hm hβ).re| ≤
        (Cfr + 1) * e ^ σ := by
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  filter_upwards [eventually_exists_chargeCeiling_abs_referenceFreeCoeff_le hρ hρ1.le L hL hL5
      hε hε4, Filter.eventually_ge_atTop 2] with m hev hm2
  intro mbar hmbar hmbar1 β hβ r₀ B hanti hr₀ hβs hB hB₁ hB₂
  obtain ⟨H, hH⟩ : ∃ H : ℕ, (Int.log L mbar⁻¹).toNat = H := ⟨_, rfl⟩
  rw [hH]
  have hh0 : (0 : ℝ) < ((L ^ H : ℕ) : ℝ) := by exact_mod_cast pow_pos (show 0 < L by omega) H
  have hsh : 0 < √((L ^ H : ℕ) : ℝ) := Real.sqrt_pos.2 hh0
  have hlog0 : 0 ≤ Int.log L mbar⁻¹ := by
    rw [Int.log_of_one_le_right L (one_le_inv_iff₀.2 ⟨hmbar, hmbar1⟩)]
    exact Nat.cast_nonneg _
  have hHz : ((H : ℕ) : ℤ) = Int.log L mbar⁻¹ := by
    rw [← hH]
    exact Int.toNat_of_nonneg hlog0
  have hmh : 1 / (L : ℝ) < mbar * ((L ^ H : ℕ) : ℝ) := by
    have h1 := (depthMass_bounds hL1 hmbar 0).1
    simp only [depthMass, Nat.cast_zero, sub_zero, zero_add, pow_one] at h1
    rw [← hHz, zpow_natCast] at h1
    rw [one_div, Nat.cast_pow]
    exact h1
  have hQ : ∀ μ ν, tsupport (β μ ν) ⊆
      Set.Icc (fun _ ↦ -r₀ : ProbeSpace) ((fun _ ↦ -r₀ : ProbeSpace) + fun _ ↦ 2 * r₀) := by
    intro μ ν y hy
    have hcl : tsupport (β μ ν) ⊆ Metric.closedBall 0 r₀ :=
      closure_minimal (fun y hy ↦ mem_closedBall_zero_iff.2 (hβs μ ν y hy))
        Metric.isClosed_closedBall
    have hyi : ∀ i, |y i| ≤ r₀ := fun i ↦ by
      have := (norm_le_pi_norm y i).trans (mem_closedBall_zero_iff.1 (hcl hy))
      rwa [Real.norm_eq_abs] at this
    refine ⟨Pi.le_def.2 fun i ↦ ?_, Pi.le_def.2 fun i ↦ ?_⟩
    · linarith [neg_abs_le (y i), hyi i]
    · change y i ≤ -r₀ + 2 * r₀
      linarith [le_abs_self (y i), hyi i]
  obtain ⟨C, hC0, HC⟩ := exists_forall_period_abs_referenceFreeCoeff_four_sub_sub_le_of_eq_mul_pow
    ⟨hρ, hρ1⟩ ⟨hmbar, hmbar1⟩ hβ hanti (mul_nonneg zero_le_two hr₀) hQ
  obtain ⟨efr₁, hefr₁, HA⟩ := hev mbar hmbar hmbar1 H ((L ^ H : ℕ) : ℝ) hH.symm rfl β r₀ B hr₀
    hB (fun μ ν ↦ (hβ μ ν).1) hβs hB₁ hB₂
  refine ⟨(1 + √((L ^ H : ℕ) : ℝ) * (2 * √((L ^ H : ℕ) : ℝ) * (1 + ((L ^ H : ℕ) : ℝ) +
      3 * ((L ^ H : ℕ) : ℝ) ^ 2) * B)) ^ 2 * (L : ℝ) ^ (6 * ε),
    C * Real.exp (mbar * (2 * r₀)) * √((L ^ H : ℕ) : ℝ),
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hL0.le _),
    mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) (Real.sqrt_nonneg _),
    min efr₁ (min 1 (Real.exp (-(2 * r₀ + 1)) / √((L ^ H : ℕ) : ℝ))),
    lt_min hefr₁ (lt_min one_pos (div_pos (Real.exp_pos _) hsh)), ?_⟩
  intro e he hefr vK Tr ℓ _ hvK hTr hℓ σ hσ
  have he1 : e ≤ efr₁ := hefr.trans (min_le_left _ _)
  have he2 : e ≤ 1 := hefr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he3 : e ≤ Real.exp (-(2 * r₀ + 1)) / √((L ^ H : ℕ) : ℝ) :=
    hefr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hes : e * √((L ^ H : ℕ) : ℝ) ≤ Real.exp (-(2 * r₀ + 1)) := (le_div_iff₀ hsh).1 he3
  have hvD : 2 * r₀ + 1 ≤ vK := by
    have := Real.log_le_log (mul_pos he hsh) hes
    rw [Real.log_exp] at this
    rw [hvK]
    linarith
  have hv1 : 1 ≤ vK := by linarith
  have hsq := pow_le_pow_depthSizeExp (r := 2) (vK := vK) hL1 0
  rw [depthLogCharge_zero] at hsq
  have hvKr : -Real.log (e * Real.sqrt ((L ^ H : ℕ) : ℝ)) ≤
      ((L ^ depthSizeExp L 2 vK 0 : ℕ) : ℝ) := by
    rw [← hvK, Nat.cast_pow]
    calc vK ≤ vK ^ 2 := by nlinarith
      _ ≤ _ := hsq
  have hM : (L : ℝ) ^ 2 ≤ ((L ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ hL1r hm2
  have hnat : L * ℓ * L = L ^ H * L ^ m * L ^ depthSizeExp L 2 vK 0 := by
    rw [hℓ, ← pow_succ, ← pow_add, ← pow_add]
    congr 1
    omega
  have hRe : ((L * ℓ : ℕ) : ℝ) = ((L ^ H : ℕ) : ℝ) * ((L ^ m : ℕ) : ℝ) *
      ((L ^ depthSizeExp L 2 vK 0 : ℕ) : ℝ) / (L : ℝ) := by
    rw [eq_div_iff hL0.ne']
    exact_mod_cast hnat
  have hℓv : vK ≤ ℓ := le_natCast_of_mul_eq_pow_depthSizeExp hL1 hm2 hv1 hTr hℓ
  have hDR : 2 * r₀ + 1 ≤ ((L * ℓ : ℕ) : ℝ) := by
    have : (ℓ : ℝ) ≤ ((L * ℓ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) hL1r
    linarith
  obtain ⟨Nuv, -, HN⟩ := @HC _ _ _ _ _ ⟨L, by omega⟩
    ⟨L * ℓ, Nat.mul_pos (by omega) (NeZero.pos ℓ)⟩ (show 2 ≤ L by omega) hh0 he he2 hσ
    (Nat.cast_nonneg _) hmh hM hvKr hRe hDR 0
  refine ⟨max Nuv 2, fun N hN x ↦ ?_⟩
  obtain ⟨hA, hB4⟩ := HA e he he1 vK Tr ℓ hvK hTr hℓ N
    ((le_of_max_le_right hN).trans (Nat.le_add_right N H)) x
  refine ⟨hA, hB4, ?_⟩
  have hη : (L : ℝ) ^ (-(N : ℤ)) * ((L * (ℓ * L ^ N) : ℕ) : ℝ) = ((L * ℓ : ℕ) : ℝ) := by
    push_cast
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hL0.ne')]
    ring
  exact HN N (le_of_max_le_left hN) (ℓ * L ^ N) (L * (ℓ * L ^ N)) ((L : ℝ) ^ (-(N : ℤ)))
    (show L * (ℓ * L ^ N) = L * ℓ * L ^ N by ring) hη x

/-- WEAKER THAN THE PRINT, said first: everything said first in
`eventually_exists_abs_referenceFreeCoeff_le_and_four_sub_sub_le` at `ε = orderedEpsilon`; the
facts of the probe class are premises. **[QED3] eq:transfer-free-input for a probe class, in the
binder shape of the premise `hfree` of `exists_commonPair_referenceWick_le_of_referenceRemainder`**
(QED3.tex 31a47c5 l.19834–19858), a REDUCTION on the facts of the class. PREMISES, named first,
and no other: `hβ` (each `β p` smooth of compact support), `hanti` (antisymmetric), `hb`
(`b m̄ p = Re b(f)` at `β p`, `b(f)` the fourth response of [PR1] at `γ_μ = diag(σ_μ, -σ_μ)` on
`ℂ⁴`, `ContinuousLinearMap.doubledPauli`). CONCLUSION: for odd `L` with the block-factor
condition, eventually in `m`, for `0 < m̄ ≤ 1` and `p` in the class there are `J, C_fr ≥ 0` and
`e_fr > 0`; for `0 < e ≤ e_fr` and the scale data a threshold `N_fr`; for `N ≥ N_fr` and every
placement `x, z, r` the three displays at `σ = (1/2)(1/4 - 9ε) - 12ε - orderedTransferLoss L`.
The support clause and the half-cell clause on `x, z, r` are not read: the bounds hold at every
lattice placement (l.19858). Proof: that statement at `ε = 1/200`, `5 ≤ L` from the block-factor
condition (`four_pow_le_and_le_rpow_of_flowParameter`), `σ ≤ 1` (`orderedTransferLoss_nonneg`);
its probe data from `hβ`: the support ball `‖y‖ ≤ r₀` from the compact supports, one bound `B > 0`
of the first and second partial derivatives (`exists_abs_partialDeriv_le`,
`exists_abs_partialDeriv_partialDeriv_le`); its response at the chamber's lifted spin family is
[PR1]'s (`probeFourthResponse_spinLift_doubledPauli`). BINDER ORDER: that of `hfree`. -/
theorem eventually_exists_abs_referenceFreeCoeff_le_of_probeClass {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (b : (mbar : ℝ) → 0 < mbar → P → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν) ∧ HasCompactSupport (β p μ ν))
    (hanti : ∀ p, adm p → ∀ μ ν, β p ν μ = -β p μ ν)
    (hb : ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 → ∀ p (hp : adm p), b mbar hm p =
      (probeFourthResponse ContinuousLinearMap.isCliffordFamily_doubledPauli hm (hβ p hp)).re) :
    ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ᶠ m in atTop, ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 → ∀ p : P, adm p →
      ∃ J Cfr : ℝ, 0 ≤ J ∧ 0 ≤ Cfr ∧ ∃ efr : ℝ, 0 < efr ∧ ∀ e : ℝ, 0 < e → e ≤ efr →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nfr : ℕ, ∀ N, Nfr ≤ N → ∀ (x : ProbeLattice) (z : ProbeSpace) (r : ℝ),
      (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) < z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i ∧
        2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i + r + 3 * (L : ℝ) ^ (-(N : ℤ))) ≤
          ℓ) →
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2| ≤
        J * e ^ (-6 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4| ≤
        16 * J ^ 2 * e ^ (-12 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 -
        3 * referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ^ 2 -
        b mbar hm p| ≤
        (Cfr + 1) * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
          orderedTransferLoss L) := by
  intro L _ hLo hLfl
  have hL5 : 5 ≤ L := le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hεv : orderedEpsilon = 1 / 200 := rfl
  have hε0 : (0 : ℝ) < orderedEpsilon := by rw [hεv]; norm_num
  have hε4 : orderedEpsilon ≤ 1 / 4 := by rw [hεv]; norm_num
  have hσ : 1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
      orderedTransferLoss L ≤ 1 := by
    have := orderedTransferLoss_nonneg (show 2 ≤ L by omega)
    rw [hεv]
    linarith
  filter_upwards [eventually_exists_abs_referenceFreeCoeff_le_and_four_sub_sub_le hρ hρ1 L hLo
    hL5 hε0 hε4] with m hev
  intro mbar hmbar hmbar1 p hp
  have hK : IsCompact (⋃ μ, ⋃ ν, tsupport (β p μ ν)) :=
    isCompact_iUnion fun μ ↦ isCompact_iUnion fun ν ↦ (hβ p hp μ ν).2.isCompact
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have hβs : ∀ μ ν y, β p μ ν y ≠ 0 → ‖y‖ ≤ max r 0 := fun μ ν y hy ↦ by
    have hy' := hr (Set.mem_iUnion₂.2 ⟨μ, ν, subset_tsupport _ hy⟩)
    rw [Metric.mem_closedBall, dist_zero_right] at hy'
    exact hy'.trans (le_max_left _ _)
  obtain ⟨B₁, hB₁⟩ := exists_abs_partialDeriv_le (hβ p hp)
  obtain ⟨B₂, hB₂⟩ := exists_abs_partialDeriv_partialDeriv_le (hβ p hp)
  have hB : 0 < |B₁| + |B₂| + 1 := by positivity
  obtain ⟨J, Cfr, hJ, hCfr, efr, hefr, HF⟩ := hev mbar hmbar hmbar1 (β p) (hβ p hp) (max r 0)
    (|B₁| + |B₂| + 1) (hanti p hp) (le_max_right _ _) hβs hB
    (fun i μ ν y ↦ (hB₁ i μ ν y).trans (by linarith [le_abs_self B₁, abs_nonneg B₂]))
    (fun i i' μ ν y ↦ (hB₂ i i' μ ν y).trans (by linarith [le_abs_self B₂, abs_nonneg B₁]))
  refine ⟨J, Cfr, hJ, hCfr, efr, hefr, fun e he he' vK Tr ℓ _ hvK hTr hℓ ↦ ?_⟩
  obtain ⟨Nfr, HN⟩ := HF e he he' vK Tr ℓ hvK hTr hℓ _ hσ
  refine ⟨Nfr, fun N hN x _ _ _ _ ↦ ?_⟩
  rw [hb mbar hmbar hmbar1 p hp, ← probeFourthResponse_spinLift_doubledPauli]
  exact HN N hN x

end AbelianGauge

/-- info: 'AbelianGauge.eventually_exists_abs_referenceFreeCoeff_le_of_probeClass' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_abs_referenceFreeCoeff_le_of_probeClass
