/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceFreeRatio
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFreeInput
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopSmallness
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTransferStopData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalLeafChargeCondition
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScaleRanges
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantInput
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LocalizationResummation

/-!
# The free input of the reference coefficients on the cutoff tori

QED3.tex 31a47c5 eq:transfer-free-input, first two displays (l.19834–19846): on the reference
torus `(ℤ/(L ℓ L^N))³` of the cutoff `N`, at the mesh `η = L^{-N}`, the free mass `m̄` and every
lattice placement, `|c_2| ≤ J e^{-6ε}` and `|c_4| ≤ 16 J² e^{-12ε}` with `J = C_b² L^{6ε}`,
below one charge ceiling chosen after the probe. The free-log bound (prop:interacting-one-cell,
eq:interacting-free-log-bound l.18185–18216) is discharged at a level of the cutoff torus with
`a_* = h/L` (`exists_abs_referenceFreeCoeff_le_of_oneCellFreeLog`), its smallness conditions by
`exists_chargeCeiling_stopSmallness_reference`, at a centred placement
(eq:interacting-admitted-placement l.17135–17140); the bound reaches every lattice placement since
"the coefficients are … independent of lattice placement" (l.19858,
`referenceFreeCoeff_latticePoint`).

* `exists_latticePoint_admittedPlacement`: a centred lattice placement is admitted.
* `eventually_exists_chargeCeiling_abs_referenceFreeCoeff_le`: the two displays on the cutoff tori.

## References

* QED3.tex 31a47c5: l.17135–17140, l.18185–18216, l.19834–19858.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- **A centred lattice placement is admitted** (QED3.tex 31a47c5
eq:interacting-admitted-placement l.17135–17140, "a centered placement satisfies
`|v + z_β - (ℓ_c/2)(1,1,1)|_∞ ≤ η/2`"): on cells of side `ℓ_c = p η / 2`, at mesh `0 < η ≤ 1`,
if `r + 3 ≤ 3 (p η)/16` then the placement `v = η ⌊p/4⌋ (1,1,1)` puts the sup-norm ball of radius
`r + 2` about `v` into `[ℓ_c/8, 7ℓ_c/8]³`. -/
theorem exists_latticePoint_admittedPlacement {p : ℕ} {η r : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hp : r + 3 ≤ 3 * ((p : ℝ) * η) / 16) :
    ∃ x : ProbeLattice, ∀ y : ProbeSpace, ‖y - (0 + latticePoint η x)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8 := by
  refine ⟨fun _ ↦ ((p / 4 : ℕ) : ℤ), fun y hy μ ↦ ?_⟩
  have hyμ : |y μ - η * ((p / 4 : ℕ) : ℝ)| ≤ r + 2 := by
    have h := (norm_le_pi_norm (y - (0 + latticePoint η fun _ ↦ ((p / 4 : ℕ) : ℤ))) μ).trans hy
    rw [Real.norm_eq_abs] at h
    simpa only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, zero_add, latticePoint,
      Int.cast_natCast] using h
  have h4 : 4 * (p / 4) ≤ p := by omega
  have h4' : p < 4 * (p / 4) + 4 := by omega
  have hq1 : (4 : ℝ) * ((p / 4 : ℕ) : ℝ) ≤ p := by exact_mod_cast h4
  have hq2 : (p : ℝ) < 4 * ((p / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast h4'
  have hq1' : 4 * (η * ((p / 4 : ℕ) : ℝ)) ≤ (p : ℝ) * η := by nlinarith
  have hq2' : (p : ℝ) * η < 4 * (η * ((p / 4 : ℕ) : ℝ)) + 4 * η := by nlinarith
  obtain ⟨hl, hu⟩ := abs_le.1 hyμ
  constructor <;> nlinarith

/-- WEAKER THAN THE PRINT, said first: the levels and charges of the one-cell analysis are those of
the level `k = K - 1` of the cutoff torus (`a_* = h/L`), not of the reference stop; the block
exponent `m` is taken eventually, the charge ceiling after the probe; `0 < ε ≤ 1/4`; the probe
data `r₀`, `B` are binders with their bounds. **[QED3] eq:transfer-free-input, first two displays,
on the cutoff tori** (QED3.tex 31a47c5 l.19834–19846 with prop:interacting-one-cell
l.18185–18216, eq:interacting-admitted-placement l.17135–17140, l.19858), a THEOREM: for `ρ ∈
(0, 1]`, odd `L ≥ 5` and `0 < ε ≤ 1/4`, eventually in the block exponent `m`, for every free mass
`0 < m̄ ≤ 1` with `h = L^H`, `H = ⌊log_L m̄⁻¹⌋`, and every smooth probe `β` vanishing off the ball
`‖y‖ ≤ r₀` with first and second partial derivatives bounded by `B > 0`, there is a ceiling
`e_fr > 0` such that for every charge `0 < e ≤ e_fr`, every `v_K = -log(e √h)`, `T_r + 1 = m + i_0`,
`L ℓ = L^{T_r + H}`, every cutoff `N` with `N + H ≥ 2` and every lattice placement `ηx`
(`η = L^{-N}`), on the torus `(ℤ/(L ℓ L^N))³` with period `ℓ L^N` and free mass `m̄`:
`|c_2| ≤ J e^{-6ε}`, `|c_4| ≤ 16 J² e^{-12ε}`, `J = (1 + √h C_β)² L^{6ε}`,
`C_β = 2 √h (1 + h + 3h²) B`. BINDER ORDER: `ρ, L, ε`; eventually `m`; `m̄`, `H`, `h`; the probe
`β, r₀, B`; `e_fr`; `e`; `v_K, T_r, ℓ`; `N`; `x`. `J` is a closed formula in `h`, `B`, `L`, `ε`;
`e_fr` reads `L, ε, m, m̄` and the probe only. -/
theorem eventually_exists_chargeCeiling_abs_referenceFreeCoeff_le {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) :
    ∀ᶠ m in Filter.atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 →
    ∀ (H : ℕ) (h : ℝ), H = (Int.log L mbar⁻¹).toNat → h = ((L ^ H : ℕ) : ℝ) →
    ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (r₀ B : ℝ), 0 ≤ r₀ → 0 < B →
      (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y‖ ≤ r₀) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
    ∃ efr : ℝ, 0 < efr ∧ ∀ e : ℝ, 0 < e → e ≤ efr →
    ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ], vK = -Real.log (e * √h) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + H) →
    ∀ N : ℕ, 2 ≤ N + H → ∀ x : ProbeLattice,
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 2| ≤
        (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ^ 2 * (L : ℝ) ^ (6 * ε) *
          e ^ (-6 * ε) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 4| ≤
        16 * ((1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ^ 2 * (L : ℝ) ^ (6 * ε)) ^ 2 *
          e ^ (-12 * ε) := by
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have hε2 : ε ≤ 1 / 2 := by linarith
  obtain ⟨𝒮, -, M₀, a, a', -, -, HF⟩ :=
    exists_abs_referenceFreeCoeff_le_of_oneCellFreeLog hρ hρ1 L hL hL5 hε hε2
      (αh := 1 / 2) (by norm_num) (by norm_num)
  have hκ : (2 * decay₀ + 2 : ℝ) ≤ L * ((2 * decay₀ + 2) - decay₀ - 1) := by
    have h0 := decay₀_nonneg
    nlinarith [mul_nonneg (sub_nonneg.2 hL2) h0]
  obtain ⟨ē₀, hē₀, HK⟩ := HF (2 * decay₀ + 2) hκ
  filter_upwards [eventually_dvd_pow_and_odd_div_and_lt_pow_and_le hL hL5
      (max (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (2 * decay₀ + 2 + 2))
        (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2)) M₀,
    Filter.eventually_ge_atTop 2] with m hm hm2
  obtain ⟨hLM, hodd, h4, hthr, hM₀⟩ := hm
  intro mbar hmbar hmbar1 H h hH hh β r₀ B hr₀ hB hβ hβs hB₁ hB₂
  have hh1 : 1 ≤ h := by
    rw [hh]
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hh0 : 0 < h := lt_of_lt_of_le one_pos hh1
  have hsh : 0 < √h := Real.sqrt_pos.2 hh0
  have hCd : 0 ≤ determinantCalibConst (32 * a * Real.exp (27 * (2 * decay₀ + 2 + 2))) 0 0
      ((L ^ m : ℕ) : ℝ) := determinantCalibConst_nonneg _ _ (Nat.cast_nonneg _)
  have hc₀ : 0 ≤ count₀ := by
    unfold count₀
    positivity
  obtain ⟨ēs, hēs, S⟩ := exists_chargeCeiling_stopSmallness_reference hL1 hε hε4 𝒮
    (determinantCalibConst (32 * a * Real.exp (27 * (2 * decay₀ + 2 + 2))) 0 0
      ((L ^ m : ℕ) : ℝ)) count₀ (2 * √h * (1 + h + 3 * h ^ 2) * B) (2 * r₀ + 4) h
    ((L ^ m : ℕ) : ℝ) hCd hc₀ (by linarith) hh0 (Nat.cast_nonneg _) (p₀ := 2) le_rfl
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = 31 * L + 6 * r₀ + 33 := ⟨_, rfl⟩
  refine ⟨min (Real.exp (-V)) (min ēs ē₀) / √h,
    div_pos (lt_min (Real.exp_pos _) (lt_min hēs hē₀)) hsh, ?_⟩
  intro e he hefr vK Tr ℓ hℓ0 hvK hTr hℓ N hN x
  have hx : 0 < e * √h := mul_pos he hsh
  have hce : e * √h ≤ min (Real.exp (-V)) (min ēs ē₀) := (le_div_iff₀ hsh).1 hefr
  have hVK : V ≤ vK := by
    have h1 := Real.log_le_log hx (hce.trans (min_le_left _ _))
    rw [Real.log_exp] at h1
    rw [hvK]
    linarith
  have hvK1 : 1 ≤ vK := by
    have : (0 : ℝ) ≤ 31 * L + 6 * r₀ := by positivity
    linarith
  have h31 : (31 * L + 16 : ℝ) < vK ^ 2 := by nlinarith [sq_nonneg (vK - 1)]
  have hi2 : 2 ≤ depthSizeExp L 2 vK 0 := two_le_depthSizeExp hL1 (by linarith) h31 0
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = N + H := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k + 1 = K := ⟨K - 1, by omega⟩
  have hkK : k ≤ K := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = (L : ℝ) ^ (-(N : ℤ)) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηd]
    exact zpow_pos hL0 _
  have hη1 : η ≤ 1 := by
    rw [hηd]
    exact zpow_le_one_of_nonpos₀ hL1r (by simp)
  have hηk : η * ((L ^ k : ℕ) : ℝ) = h / L := by
    rw [hh, eq_div_iff hL0.ne']
    have h1 : ((L ^ k : ℕ) : ℝ) * L = (L : ℝ) ^ N * (L : ℝ) ^ H := by
      rw [← pow_add]
      push_cast
      rw [← pow_succ, hk, hK]
    rw [mul_assoc, h1, ← mul_assoc, hηd, _root_.zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ hL0.ne'), one_mul]
    exact (Nat.cast_pow L H).symm
  have hside : L * chamberFlowSide L m Tr K k = L ^ depthSizeExp L 2 vK 0 := by
    rw [chamberFlowSide, ← pow_succ']
    congr 1
    omega
  have hp : L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)) = L * (ℓ * L ^ N) := by
    rw [chamberFlowSide, ← mul_assoc L ℓ, hℓ, ← pow_add L (Tr + H) N,
      show L ^ k * (L * (L ^ m * L ^ (Tr + (K - k) - m - 1))) =
        L ^ (k + 1 + m + (Tr + (K - k) - m - 1)) by ring]
    congr 1
    omega
  have hn : L ^ 0 * (L * (L ^ m * chamberFlowSide L m Tr K 0)) = L * (ℓ * L ^ N) := by
    rw [chamberFlowSide, ← mul_assoc L ℓ, hℓ, ← pow_add L (Tr + H) N,
      show L ^ 0 * (L * (L ^ m * L ^ (Tr + (K - 0) - m - 1))) =
        L ^ (0 + 1 + m + (Tr + (K - 0) - m - 1)) by ring]
    congr 1
    omega
  have h31f : 31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m Tr K k : ℕ) : ℝ) := by
    rw [hside]
    push_cast
    exact lt_pow_depthSizeExp hL1 (by linarith) h31 0
  obtain ⟨q, hqd⟩ : ∃ q : ℕ → ℝ, ∀ i, q i = Real.exp (-depthLogCharge L vK (K - i)) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨αχ, hαd⟩ : ∃ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ,
      ∀ i, αχ i = fun _ ↦ Real.pi / q i := ⟨_, fun _ ↦ rfl⟩
  have hqpos : ∀ i, 0 < q i := fun i ↦ by
    rw [hqd i]
    exact Real.exp_pos _
  have hqk : q k ≤ e * √h := by
    have h1 := le_depthLogCharge (vK := vK) hL1.le (K - k)
    rw [hqd k, show e * √h = Real.exp (-vK) by rw [hvK, neg_neg, Real.exp_log hx]]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨hq0, hqs, hα, -, -⟩ := levelData_of_eq_exp_neg_depthLogCharge hqd hαd hkK
    (hqk.trans (hce.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hχ : ∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) = -1 := by
    intro j _ I
    rw [hαd j]
    have hne : ((q j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hqpos j).ne'
    have hpi : ((q j : ℝ) : ℂ) * ((Real.pi : ℂ) / (q j : ℂ)) = Real.pi := by field_simp
    change Complex.exp (Complex.I * (q j : ℂ) * ((Real.pi / q j : ℝ) : ℂ)) = -1
    rw [Complex.ofReal_div, mul_assoc, hpi, mul_comm]
    exact Complex.exp_pi_mul_I
  have hes : q k = e * √(η * ((L ^ k : ℕ) : ℝ)) := by
    have hlog2 : depthLogCharge L vK 1 = vK + Real.log (√(L : ℝ)) := by
      rw [depthLogCharge, Real.log_sqrt (Nat.cast_nonneg L)]
      push_cast
      ring
    have e1 : Real.exp (-vK) = e * √h := by rw [hvK, neg_neg, Real.exp_log hx]
    have e2 : Real.exp (-Real.log (√(L : ℝ))) = (√(L : ℝ))⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (Real.sqrt_pos.2 hL0)]
    rw [hqd k, hηk, show K - k = 1 by omega, hlog2, neg_add, Real.exp_add, e1, e2,
      Real.sqrt_div' _ hL0.le, div_eq_mul_inv, mul_assoc]
  have hes1 : q k ≤ 1 := hqk.trans (hce.trans ((min_le_left _ _).trans
    ((Real.exp_le_exp.2 (by linarith : -V ≤ 0)).trans_eq Real.exp_zero)))
  have hμ : (L : ℝ) ^ k * depthMass L mbar K = depthMass L mbar 1 := by
    simp only [depthMass]
    rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ hL0.ne']
    congr 2
    omega
  have hμ0 : 0 < (L : ℝ) ^ k * depthMass L mbar K := by
    rw [hμ]
    exact depthMass_pos hL1 hmbar 1
  have hμ3 : (L : ℝ)⁻¹ ^ 3 < (L : ℝ) ^ k * depthMass L mbar K := by
    rw [hμ]
    refine lt_of_le_of_lt ?_ (depthMass_bounds hL1 hmbar 1).1
    exact pow_le_pow_of_le_one (inv_nonneg.2 hL0.le) (inv_le_one_of_one_le₀ hL1r)
      (by norm_num)
  have hvr : depthLogCharge L vK (K - k) ≤ ((L * chamberFlowSide L m Tr K k : ℕ) : ℝ) := by
    have h1 := sq_depthLogCharge_le_pow_depthSizeExp hL1 hvK1 le_rfl 0
    rw [depthLogCharge_zero] at h1
    have h2 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
    have h3 : (L : ℝ) ≤ vK := by
      have : (0 : ℝ) ≤ 30 * L + 6 * r₀ + 33 := by positivity
      linarith
    have h4 : 3 / 2 * vK ≤ vK ^ 2 := by
      have := mul_nonneg (show (0 : ℝ) ≤ vK - 3 / 2 by linarith) (show (0 : ℝ) ≤ vK by linarith)
      nlinarith
    rw [show K - k = 1 by omega, hside, depthLogCharge]
    push_cast
    linarith
  obtain ⟨S1, S2, -, -⟩ := S (depthLogCharge L vK (K - k))
    (by rw [← hqd k]; exact hqk.trans (hce.trans ((min_le_right _ _).trans (min_le_left _ _))))
    ((L : ℝ) ^ k * depthMass L mbar K) hμ3 (η * ((L ^ k : ℕ) : ℝ)) (Or.inl hηk) _ hvr
  rw [← hqd k] at S1 S2
  have hℓv : vK ≤ ℓ := le_natCast_of_mul_eq_pow_depthSizeExp hL1 hm2 hvK1 hTr hℓ
  have hpη : ((ℓ * L ^ N : ℕ) : ℝ) * η = ℓ := by
    rw [hηd]
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hL0.ne', add_neg_cancel, zpow_zero, mul_one]
  obtain ⟨x', hx'⟩ := exists_latticePoint_admittedPlacement (p := ℓ * L ^ N) (r := r₀) hη hη1
    (by rw [hpη]; linarith)
  have hmη : mbar * η = depthMass L mbar K := by
    have h0 : 0 ≤ Int.log L mbar⁻¹ := by
      rw [Int.log_of_one_le_right L (one_le_inv_iff₀.2 ⟨hmbar, hmbar1⟩)]
      exact Nat.cast_nonneg _
    have hH' : ((H : ℕ) : ℤ) = Int.log L mbar⁻¹ := by
      rw [hH]
      exact Int.toNat_of_nonneg h0
    rw [hηd, depthMass]
    congr 2
    rw [hK]
    push_cast
    omega
  have key := HK (32 * a * Real.exp (27 * (2 * decay₀ + 2 + 2))) 0 0 le_rfl le_rfl m Tr K k
    hLM hodd h4 (le_of_max_le_left hthr) (le_of_max_le_right hthr) hM₀ hk1
    (fun j hj ↦ ⟨by omega, by omega⟩) h31f mbar hmbar q αχ hq0 hqs hα hχ β 0 η r₀ B hη hη1
    hr₀ hB hβ (fun μ ν y hy ↦ by rw [sub_zero]; exact hβs μ ν y hy) hB₁ hB₂ (ℓ * L ^ N)
    (latticePoint η x') hp hx' h e hh1 he (Or.inl hηk) hes hes1
    ((L : ℝ) ^ k * depthMass L mbar K) hμ0 le_rfl S2 S1 (L * (ℓ * L ^ N)) hn mbar hmη
  simp only [referenceFreeCoeff_latticePoint] at key ⊢
  rw [hηd] at key
  exact key

end AbelianGauge
