/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.MatterPartition
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScale
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPartition

/-!
# The partition comparison of the two reference tori as a reduction

QED3.tex 31a47c5 thm:term-common-partition (l.15103–15114, proof l.15115–15149): on the two
reference tori `n_* = R_*/η` and `L n_*`, with the same real mass,
`|D_mat| = |L³ log z_{r,n_*} - log z_{r,L n_*}| ≤ C_mat = (L³ + 1)(ε₅(1/L) + 1)`; this is the
input `hmat` of `referenceWickBound_le_transferCU` (`AbelianGauge/ReferenceTransferPrinted`).

* `mul_neg_log_one_sub_exp_neg_mul_le`: `ε₅(x) = C (-log (1 - e^{-κ x}))` decreases on
  `(0, ∞)` (eq:term-epsilon-five l.14539–14542; the carrier form of
  `exists_abs_log_det_chamberDirac_sub_le`).
* `inv_lt_depthMass_mul_pow`: **the step `m̄ R_* > 1/L` of l.15147 holds**: in depth form
  `μ̂_s ℓ = m̄ h L^T > 1/L` at every side `ℓ = L^{T+s}` (`inv_depthMass_lt`; l.13335–13336,
  l.13469–13471).
* `two_mul_add_le_two_mul_rpow`: the second inequality of eq:term-partition-free-bound
  (l.15035, proof l.15091–15095), on the terminal values of the errors as NAMED PREMISES
  (eq:term-remainder-errors l.14855–14862 with eq:term-stop-conditions l.14831–14843).
* `abs_log_partition_sub_le_two_mul_rpow_of_twistAverage`: eq:term-partition-free-bound in full,
  a REDUCTION (with `abs_log_partition_sub_le_of_twistAverage`).
* `abs_matterDefect_le_of_partitionFreeBound`: thm:term-common-partition as a **REDUCTION, NOT
  the source statement**, abstract in the partitions; its premises, first:
  eq:term-partition-free-bound at both stops, the terminal vacuum `|ε_k^v| ℓ_*³ ≤ e_*^α` at
  both (l.15119–15124), eq:term-free-average-error at both (l.14560–14564, arguments `m̄ R_*`
  and `m̄ L R_*`), the stop condition `e_*^α ≤ 1/8` at both (l.14837) and `m̄ R_* > 1/L`.
* `matterDefect_matterPartition_le_of_partitionFreeBound`: the same in the shape of `hmat`, at
  `matterPartition n` and `matterPartition (L n)` with the same data, the argument of `ε₅` being
  `μ̂_s L^{T+s} = μ_* ℓ_* = m̄ R_*`, and l.15147 discharged by the carrier.
* Witnesses: `abs_matterDefect_le_of_partitionFreeBound_witness` (nonzero defect `27/4`),
  `two_mul_add_le_two_mul_rpow_witness`.

Weaker than the print: the partitions and `z^free` are abstract reals (`z^free_{r,n}`,
l.14551–14556, is not yet a carrier definition); the stop values of the errors, the terminal
vacuum bound, the stop condition and the free average error are named premises (outputs of
thm:rgfl-common-pair and of prop:term-free-pressure, owed). The print bounds `3 e_*^α ≤ 3 e_K^α`
and `e_K^α ≤ 1/8` (from `ē₀^ε ≤ 1/4`, l.13376); the stop condition `e_*^α ≤ 1/8` at each stop
gives the same constant directly.

## References

* QED3.tex 31a47c5 §subsec:term-partition-bounds l.15000–15149; prop:rgfl-scales l.13401–13472.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace AbelianGauge

/-- **`ε₅` decreases** (QED3.tex 31a47c5 eq:term-epsilon-five l.14539–14542, used at l.15147):
`x ↦ C (-log (1 - e^{-κ x}))` is antitone on `(0, ∞)` for `0 ≤ C` and `0 < κ`. -/
theorem mul_neg_log_one_sub_exp_neg_mul_le {C κ x y : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) (hx : 0 < x)
    (hxy : x ≤ y) :
    C * -Real.log (1 - Real.exp (-(κ * y))) ≤ C * -Real.log (1 - Real.exp (-(κ * x))) := by
  refine mul_le_mul_of_nonneg_left (neg_le_neg ?_) hC
  have h1 : Real.exp (-(κ * x)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (neg_neg_of_pos (mul_pos hκ hx))
  have h2 : Real.exp (-(κ * y)) ≤ Real.exp (-(κ * x)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hxy hκ.le))
  exact Real.log_le_log (by linarith) (by linarith)

/-- **`m̄ R > 1/L` at every side of the flow** (QED3.tex 31a47c5 l.15147, from `m̄ h ∈ (1/L, 1]`,
l.13335–13336, l.13469–13471): in depth form `μ̂_s ℓ = m̄ h L^T > 1/L` for the side
`ℓ = L^{T+s}` (`inv_depthMass_lt`); at `R_* = h L^{T*}` it is the step of l.15147. -/
theorem inv_lt_depthMass_mul_pow {L : ℕ} (hL : 1 < L) {mbar : ℝ} (hm : 0 < mbar) (T s : ℕ) :
    (L : ℝ)⁻¹ < depthMass L mbar s * (L : ℝ) ^ (T + s) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have hμ := depthMass_pos hL hm s
  have h := inv_depthMass_lt hL hm T s
  rw [inv_lt_iff_one_lt_mul₀ hμ] at h
  rw [inv_lt_iff_one_lt_mul₀ hL0]
  have e : (L : ℝ) * (L : ℝ) ^ (T + s) * depthMass L mbar s =
      depthMass L mbar s * (L : ℝ) ^ (T + s) * L := by ring
  rw [e] at h
  exact h

/-- **The second inequality of eq:term-partition-free-bound** (QED3.tex 31a47c5 l.15035, proof
l.15091–15095) on the terminal values of the errors, NAMED PREMISES: `ε₁ ≤ ½ e_*^{1/4-9ε}`
(eq:term-remainder-errors l.14855–14857), `ε₂ ≤ e_*`, `ε₃ ≤ e_*/2`, `ε₄ ≤ ε₃` (l.14861–14862,
from eq:term-stop-conditions l.14831–14843), the stop condition `e_*^{1/4-9ε} ≤ 1/8` (l.14837)
and `0 ≤ ε ≤ 1/200` (l.13374): `2ε₁ + ε₂ + 2ε₃ + 2ε₄ ≤ 2 e_*^{1/4-9ε}`. -/
theorem two_mul_add_le_two_mul_rpow {e ε ε₁ ε₂ ε₃ ε₄ : ℝ} (he : 0 < e) (hε : 0 ≤ ε)
    (hε200 : ε ≤ 1 / 200) (he8 : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hε₁ : ε₁ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε)) (hε₂ : ε₂ ≤ e) (hε₃ : ε₃ ≤ e / 2)
    (hε₄ : ε₄ ≤ ε₃) :
    2 * ε₁ + ε₂ + 2 * ε₃ + 2 * ε₄ ≤ 2 * e ^ (1 / 4 - 9 * ε) := by
  have hα : 0 < 1 / 4 - 9 * ε := by linarith
  have he1 : e ≤ 1 := by
    by_contra h
    have := Real.one_lt_rpow (lt_of_not_ge h) hα
    linarith
  have hu : e ^ (1 / 4 : ℝ) ≤ e ^ (1 / 4 - 9 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)
  have hu0 : 0 ≤ e ^ (1 / 4 : ℝ) := Real.rpow_nonneg he.le _
  have hu4 : (e ^ (1 / 4 : ℝ)) ^ 4 = e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]
    norm_num
  have hu8 : e ^ (1 / 4 : ℝ) ≤ 1 / 8 := hu.trans he8
  have h3 : 3 * e ≤ e ^ (1 / 4 : ℝ) := by
    have hc : (e ^ (1 / 4 : ℝ)) ^ 3 ≤ (1 / 8) ^ 3 := pow_le_pow_left₀ hu0 hu8 3
    have hm : e ^ (1 / 4 : ℝ) * (e ^ (1 / 4 : ℝ)) ^ 3 ≤ e ^ (1 / 4 : ℝ) * (1 / 8) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hu0
    have hp : (e ^ (1 / 4 : ℝ)) ^ 4 = e ^ (1 / 4 : ℝ) * (e ^ (1 / 4 : ℝ)) ^ 3 := by ring
    rw [hu4] at hp
    nlinarith
  linarith

/-- **Witness of `two_mul_add_le_two_mul_rpow`** at `ε = 0`, `e_* = 8⁻⁴`, with every error at its
largest allowed value: `2 (1/16) + 8⁻⁴ + 2 (8⁻⁴/2) + 2 (8⁻⁴/2) ≤ 2 (8⁻⁴)^{1/4}`. -/
theorem two_mul_add_le_two_mul_rpow_witness :
    2 * (1 / 2 * ((1 / 8 : ℝ) ^ 4) ^ (1 / 4 - 9 * 0 : ℝ)) + (1 / 8 : ℝ) ^ 4 +
        2 * ((1 / 8 : ℝ) ^ 4 / 2) + 2 * ((1 / 8 : ℝ) ^ 4 / 2) ≤
      2 * ((1 / 8 : ℝ) ^ 4) ^ (1 / 4 - 9 * 0 : ℝ) := by
  have h8 : ((1 / 8 : ℝ) ^ 4) ^ (1 / 4 - 9 * 0 : ℝ) = 1 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    norm_num
  exact two_mul_add_le_two_mul_rpow (by norm_num) le_rfl (by norm_num) (by rw [h8])
    le_rfl le_rfl le_rfl le_rfl

/-- **REDUCTION of QED3.tex 31a47c5 prop:term-partition-bounds, eq:term-partition-free-bound
(both inequalities, l.15031–15035), NOT the source statement**: the premises of
`abs_log_partition_sub_le_of_twistAverage` (eq:term-small-field-mass at every twist,
eq:term-full-mass, eq:term-penalty-twist-bound, eq:term-matter-normalization, the twist
averages) and the terminal values of the errors (`two_mul_add_le_two_mul_rpow`) give
`|log z - log z^free - V_in + V_k| ≤ 2 e_*^{1/4-9ε}`. -/
theorem abs_log_partition_sub_le_two_mul_rpow_of_twistAverage {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {G R Dθ : Θ → ℝ}
    {z zfree Vin Vk D0 ν1 νG ε₁ ε₂ ε₃ ε₄ e ε : ℝ}
    (he : 0 < e) (hε : 0 ≤ ε) (hε200 : ε ≤ 1 / 200) (he8 : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hε₁e : ε₁ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε)) (hε₂e : ε₂ ≤ e) (hε₃e : ε₃ ≤ e / 2)
    (hε₄₃ : ε₄ ≤ ε₃) (hε₁ : 0 ≤ ε₁) (hε₄ : 0 ≤ ε₄)
    (hG : Integrable G μ) (hRi : Integrable R μ) (hDi : Integrable Dθ μ)
    (hR : ∀ θ, 0 < R θ) (hD : ∀ θ, 0 < Dθ θ) (hD0 : 0 < D0)
    (hsmall : ∀ θ, Real.exp (-Vk) * R θ * (1 - ε₁) * (1 - ε₄) ≤ G θ ∧
      G θ ≤ Real.exp (-Vk) * R θ * (1 + ε₁))
    (htwist : ∀ θ, |Real.log (R θ) - Real.log (Dθ θ / D0)| ≤ ε₂)
    (hνG : νG = ∫ θ, G θ ∂μ) (hFl : (1 - ε₃) * ν1 ≤ νG) (hFu : νG ≤ ν1)
    (hz : z = Real.exp Vin * D0 * ν1) (hzfree : zfree = ∫ θ, Dθ θ ∂μ) :
    |Real.log z - Real.log zfree - Vin + Vk| ≤ 2 * e ^ (1 / 4 - 9 * ε) := by
  have hα : 0 < 1 / 4 - 9 * ε := by linarith
  have he1 : e ≤ 1 := by
    by_contra h
    have := Real.one_lt_rpow (lt_of_not_ge h) hα
    linarith
  have hε₃ : 0 ≤ ε₃ := hε₄.trans hε₄₃
  refine (abs_log_partition_sub_le_of_twistAverage μ hG hRi hDi hR hD hD0 hε₁ (by linarith)
    hε₃ (by linarith) hε₄ (by linarith) hsmall htwist hνG hFl hFu hz hzfree).trans ?_
  exact two_mul_add_le_two_mul_rpow he hε hε200 he8 hε₁e hε₂e hε₃e hε₄₃

/-- **REDUCTION of QED3.tex 31a47c5 thm:term-common-partition (l.15103–15114, proof
l.15115–15149), NOT the source statement**, abstract in the partitions `z₁ = z_{r,n}`,
`z₂ = z_{r,Ln}` and the free partitions `z^free`. Premises, first: eq:term-partition-free-bound
at both stops (`hPF₁`, `hPF₂`: `V_in = v n³` with the common vacuum density `v = ε_{0,N}^v(e)`),
the terminal vacuum `|V_k| ≤ e_*^α` at both (`hV₁`, `hV₂`, l.15119–15124),
eq:term-free-average-error at both (`hE₁`, `hE₂`, l.14560–14564; `p = p_ch^0(m̄η)`, arguments
`m̄ R_*` and `m̄ L R_*`), the stop condition `e_*^α ≤ 1/8` at both (l.14837) and `m̄ R_* > 1/L`
(l.15147; `inv_lt_depthMass_mul_pow`). Conclusion:
`|L³ log z₁ - log z₂| ≤ (L³ + 1)(ε₅(1/L) + 1)`, `ε₅(x) = C (-log (1 - e^{-κ x}))`. -/
theorem abs_matterDefect_le_of_partitionFreeBound (L : ℕ) (hL : 1 ≤ L)
    {z₁ z₂ zf₁ zf₂ v p n V₁ V₂ e₁ e₂ α C κ mR : ℝ}
    (hPF₁ : |Real.log z₁ - Real.log zf₁ - v * n ^ 3 + V₁| ≤ 2 * e₁ ^ α)
    (hPF₂ : |Real.log z₂ - Real.log zf₂ - v * ((L : ℝ) * n) ^ 3 + V₂| ≤ 2 * e₂ ^ α)
    (hV₁ : |V₁| ≤ e₁ ^ α) (hV₂ : |V₂| ≤ e₂ ^ α)
    (hE₁ : |Real.log zf₁ - n ^ 3 * p| ≤ C * -Real.log (1 - Real.exp (-(κ * mR))))
    (hE₂ : |Real.log zf₂ - ((L : ℝ) * n) ^ 3 * p| ≤
      C * -Real.log (1 - Real.exp (-(κ * ((L : ℝ) * mR)))))
    (he₁ : e₁ ^ α ≤ 1 / 8) (he₂ : e₂ ^ α ≤ 1 / 8) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hmR : (L : ℝ)⁻¹ < mR) :
    |matterDefect L z₁ z₂| ≤
      ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := zero_lt_one.trans_le hL1
  have hinv : 0 < (L : ℝ)⁻¹ := inv_pos.2 hL0
  have hmR0 : 0 < mR := hinv.trans hmR
  set c := C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) with hcdef
  have h5₁ : C * -Real.log (1 - Real.exp (-(κ * mR))) ≤ c :=
    mul_neg_log_one_sub_exp_neg_mul_le hC hκ hinv hmR.le
  have h5₂ : C * -Real.log (1 - Real.exp (-(κ * ((L : ℝ) * mR)))) ≤ c :=
    mul_neg_log_one_sub_exp_neg_mul_le hC hκ hinv
      (hmR.le.trans (le_mul_of_one_le_left hmR0.le hL1))
  set Q₁ := Real.log z₁ - Real.log zf₁ - v * n ^ 3 with hQ₁def
  set Q₂ := Real.log z₂ - Real.log zf₂ - v * ((L : ℝ) * n) ^ 3 with hQ₂def
  set E₁ := Real.log zf₁ - n ^ 3 * p with hE₁def
  set E₂ := Real.log zf₂ - ((L : ℝ) * n) ^ 3 * p with hE₂def
  have hQ₁ : |Q₁| ≤ 3 / 8 := by
    obtain ⟨a₁, a₂⟩ := abs_le.1 hPF₁
    obtain ⟨b₁, b₂⟩ := abs_le.1 hV₁
    rw [abs_le]
    constructor <;> linarith
  have hQ₂ : |Q₂| ≤ 3 / 8 := by
    obtain ⟨a₁, a₂⟩ := abs_le.1 hPF₂
    obtain ⟨b₁, b₂⟩ := abs_le.1 hV₂
    rw [abs_le]
    constructor <;> linarith
  have hE₁' : |E₁| ≤ c := hE₁.trans h5₁
  have hE₂' : |E₂| ≤ c := hE₂.trans h5₂
  have hkey : matterDefect L z₁ z₂ = (L : ℝ) ^ 3 * Q₁ - Q₂ + ((L : ℝ) ^ 3 * E₁ - E₂) := by
    rw [matterDefect, hQ₁def, hQ₂def, hE₁def, hE₂def]
    ring
  have hL3 : 0 ≤ (L : ℝ) ^ 3 := by positivity
  rw [hkey]
  calc |(L : ℝ) ^ 3 * Q₁ - Q₂ + ((L : ℝ) ^ 3 * E₁ - E₂)|
      ≤ |(L : ℝ) ^ 3 * Q₁ - Q₂| + |(L : ℝ) ^ 3 * E₁ - E₂| := abs_add_le _ _
    _ ≤ ((L : ℝ) ^ 3 * |Q₁| + |Q₂|) + ((L : ℝ) ^ 3 * |E₁| + |E₂|) := by
        refine add_le_add ((abs_sub _ _).trans ?_) ((abs_sub _ _).trans ?_)
        · rw [abs_mul, abs_of_nonneg hL3]
        · rw [abs_mul, abs_of_nonneg hL3]
    _ ≤ ((L : ℝ) ^ 3 * (3 / 8) + 3 / 8) + ((L : ℝ) ^ 3 * c + c) := by
        gcongr
    _ ≤ ((L : ℝ) ^ 3 + 1) * (c + 1) := by nlinarith

/-- **thm:term-common-partition in the shape of `hmat`** (QED3.tex 31a47c5 l.15103–15149; the
input `hmat` of `referenceWickBound_le_transferCU`): REDUCTION, NOT the source statement, at
`z_{r,n} = matterPartition n` and `z_{r,Ln} = matterPartition (L n)` with the same charge, spins,
weights and mass. Premises, first, as in `abs_matterDefect_le_of_partitionFreeBound`; the
argument of `ε₅` is `μ̂_s L^{T+s}` (`= μ_* ℓ_* = m̄ R_*`, l.13471) on the smaller torus and `L`
times it on the larger, and the step `m̄ R_* > 1/L` (l.15147) is discharged by the carrier
(`inv_lt_depthMass_mul_pow`). Conclusion: the matter defect is at most
`C_mat = (L³ + 1)(ε₅(1/L) + 1)` in absolute value, and so `hmat` holds at `C_mat`. -/
theorem matterDefect_matterPartition_le_of_partitionFreeBound {s : Type*} [Fintype s]
    [DecidableEq s] {L : ℕ} (hL : 1 < L) (n : ℕ) [NeZero L] [NeZero n] (q : ℝ)
    (σ : Fin 3 → Matrix s s ℂ) (wt : Fin 4 → ℝ) (ρ M : ℝ)
    {zf₁ zf₂ v p V₁ V₂ e₁ e₂ α C κ mbar : ℝ} (T d : ℕ)
    (hPF₁ : |Real.log (matterPartition n q σ wt ρ M) - Real.log zf₁ - v * (n : ℝ) ^ 3 + V₁| ≤
      2 * e₁ ^ α)
    (hPF₂ : |Real.log (matterPartition (L * n) q σ wt ρ M) - Real.log zf₂ -
      v * ((L * n : ℕ) : ℝ) ^ 3 + V₂| ≤ 2 * e₂ ^ α)
    (hV₁ : |V₁| ≤ e₁ ^ α) (hV₂ : |V₂| ≤ e₂ ^ α)
    (hE₁ : |Real.log zf₁ - (n : ℝ) ^ 3 * p| ≤
      C * -Real.log (1 - Real.exp (-(κ * (depthMass L mbar d * (L : ℝ) ^ (T + d))))))
    (hE₂ : |Real.log zf₂ - ((L * n : ℕ) : ℝ) ^ 3 * p| ≤
      C * -Real.log (1 - Real.exp (-(κ * ((L : ℝ) * (depthMass L mbar d * (L : ℝ) ^ (T + d)))))))
    (he₁ : e₁ ^ α ≤ 1 / 8) (he₂ : e₂ ^ α ≤ 1 / 8) (hC : 0 ≤ C) (hκ : 0 < κ) (hm : 0 < mbar) :
    |matterDefect L (matterPartition n q σ wt ρ M) (matterPartition (L * n) q σ wt ρ M)| ≤
        ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
      matterDefect L (matterPartition n q σ wt ρ M) (matterPartition (L * n) q σ wt ρ M) ≤
        ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  have hLn : ((L * n : ℕ) : ℝ) = (L : ℝ) * n := Nat.cast_mul L n
  rw [hLn] at hPF₂ hE₂
  have h := abs_matterDefect_le_of_partitionFreeBound L hL.le hPF₁ hPF₂ hV₁ hV₂ hE₁ hE₂ he₁ he₂
    hC hκ (inv_lt_depthMass_mul_pow hL hm T d)
  exact ⟨h, (le_abs_self _).trans h⟩

/-- **Witness of `abs_matterDefect_le_of_partitionFreeBound`** with a nonzero defect: at `L = 3`,
`n = 1`, `z₁ = e^{1/4}`, `z₂ = z^free = 1`, `v = p = V = 0`, `e_* = 1/8`, `α = 1`, `C = 0`,
`κ = 1`, `m̄ R_* = 1`, every premise holds (`hPF₁` with equality), and the defect is
`27/4 ≤ 28 (ε₅(1/3) + 1)`. -/
theorem abs_matterDefect_le_of_partitionFreeBound_witness :
    matterDefect 3 (Real.exp (1 / 4)) 1 = 27 / 4 ∧
      |matterDefect 3 (Real.exp (1 / 4)) 1| ≤
        (((3 : ℕ) : ℝ) ^ 3 + 1) * (0 * -Real.log (1 - Real.exp (-(1 * ((3 : ℕ) : ℝ)⁻¹))) + 1) := by
  refine ⟨?_, abs_matterDefect_le_of_partitionFreeBound 3 (by norm_num) (zf₁ := 1) (zf₂ := 1)
    (v := 0) (p := 0) (n := 1) (V₁ := 0) (V₂ := 0) (e₁ := 1 / 8) (e₂ := 1 / 8) (α := 1)
    (C := 0) (κ := 1) (mR := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ le_rfl one_pos ?_⟩
  · rw [matterDefect, Real.log_exp, Real.log_one]
    norm_num
  · rw [Real.log_exp, Real.log_one, Real.rpow_one]
    norm_num
  · rw [Real.log_one, Real.rpow_one]
    norm_num
  · rw [Real.rpow_one]
    norm_num
  · rw [Real.rpow_one]
    norm_num
  · rw [Real.log_one]
    simp
  · rw [Real.log_one]
    simp
  · rw [Real.rpow_one]
  · rw [Real.rpow_one]
  · norm_num

end AbelianGauge
