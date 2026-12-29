/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionSpec

/-!
# A closed instance of prop:rgnl-scaled-correction at `k = 0`, at a block factor of the print

QED3.tex 31a47c5, prop:rgnl-scaled-correction (l.12525–12544) at `k = 0`, where the source's
level-zero ball is `{(m, 0)}` (l.8688–8690), in the form of
`exists_chargeCeiling_levelZeroScaledCorrection_spec` (conjuncts (1)–(4) and (5′)), with every
hypothesis discharged at ONE block factor that satisfies the printed conditions on `L` (review
RV87 F1, F2, F9).

* `Polymer.exp_decay₀`, `Polymer.one_le_decay₀`: `e^{κ₀} = 72^54` and `κ₀ ≥ 1` for
  `κ₀ = 54 log 72`.
* `constantsL_kappa_of_le`: the two `κ`-lines of eq:constants-L (l.20882–20891),
  `L (κ - 6κ₀ - 4) - 1 ≥ κ` and `c_rb L³ exp(-L (κ - κ₀ - 1) + κ) ≤ 1/2`, hold for every
  `L ≥ 7` and every `κ ≥ 7κ₀ + 7`.
* `odd_and_constantsL_seven_pow_fourHundred`: `L = 7^400` is odd, `L ≥ 13` (l.13358, l.19444),
  `L ≥ 4^8` (l.11240), and satisfies every line of eq:constants-L (`L^{1/8-3ε̄/2} ≥ 2400`, also
  l.9485; `c_fl L^{-3/8+6ε̄} ≤ 1/16`, also l.13377 and l.10187–10189; the two `κ`-lines) and the
  remaining `L`-conditions of l.13377 (`c_fl ≥ 1`, `L^{-5/8} ≤ 1/4`); `c_fl = 61 c_X K_pol`,
  `c_rb = c_X K_pol`, `c_X = 54`, `K_pol = 72^54/36` (l.20875–20876). (`7^36` fails the `c_fl`
  line: RV87 F2.)
* `exists_levelZeroScaledCorrection_spec_instance`: the closed instance.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge CubicalCell AffineSignedPerm Filter
  SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Topology

namespace AbelianGauge

open Extraction Polymer

/-- **`e^{κ₀} = 72^54`** for `κ₀ = 54 log 72` (so `K_pol = e^{κ₀}/36 = 72^54/36`, l.20875). -/
theorem Polymer.exp_decay₀ : Real.exp decay₀ = 72 ^ 54 := by
  rw [decay₀, show (54 : ℝ) * Real.log 72 = ((54 : ℕ) : ℝ) * Real.log 72 by norm_num,
    Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- **`κ₀ = 54 log 72 ≥ 1`** (`e ≤ 72`). -/
theorem Polymer.one_le_decay₀ : 1 ≤ decay₀ := by
  have h72 : Real.exp 1 ≤ 72 := by
    have := Real.exp_one_lt_d9
    linarith
  have h := Real.log_le_log (Real.exp_pos 1) h72
  rw [Real.log_exp] at h
  rw [decay₀]
  nlinarith

/-- **The two `κ`-lines of eq:constants-L at every `L ≥ 7`** (QED3.tex 31a47c5 l.20882–20891):
for every `κ ≥ 7κ₀ + 7`, `L (κ - 6κ₀ - 4) - 1 ≥ κ` and
`c_rb L³ exp(-L (κ - κ₀ - 1) + κ) ≤ 1/2`, `c_rb = c_X K_pol = 54 e^{κ₀}/36`. The second from
`L³ ≤ 6 e^{2(L-1)}` (`x³/3! ≤ eˣ`), `κ₀ - L (κ - κ₀ - 1) + κ ≤ -6 (L - 1)` and `e^{24} ≥ 25`. -/
theorem constantsL_kappa_of_le {L κ : ℝ} (hL : 7 ≤ L) (hκ : 7 * decay₀ + 7 ≤ κ) :
    κ ≤ L * (κ - 6 * decay₀ - 4) - 1 ∧
      sizeConst * count₀ * L ^ 3 * Real.exp (-L * (κ - decay₀ - 1) + κ) ≤ 1 / 2 := by
  have hd : 1 ≤ decay₀ := one_le_decay₀
  have hL7 : (0 : ℝ) ≤ L - 7 := by linarith
  have hκ6 : (0 : ℝ) ≤ κ - 6 * decay₀ - 4 := by linarith
  refine ⟨by nlinarith [mul_nonneg hL7 hκ6], ?_⟩
  have hx : 0 ≤ 2 * (L - 1) := by linarith
  have hcube : L ^ 3 ≤ 6 * Real.exp (2 * (L - 1)) := by
    have h := Real.pow_div_factorial_le_exp _ hx 3
    have h3 : L ^ 3 ≤ (2 * (L - 1)) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    norm_num [Nat.factorial] at h
    linarith
  have hexp : decay₀ + (-L * (κ - decay₀ - 1) + κ) ≤ -6 * (L - 1) := by
    have hκ7 : (0 : ℝ) ≤ κ - decay₀ - 7 := by linarith
    nlinarith [mul_nonneg hL7 hκ7]
  have h24 : Real.exp (-24) ≤ 1 / 25 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (24 : ℝ)])
  have h4 : Real.exp (-(4 * (L - 1))) ≤ Real.exp (-24) := Real.exp_le_exp.2 (by linarith)
  calc sizeConst * count₀ * L ^ 3 * Real.exp (-L * (κ - decay₀ - 1) + κ)
      = 54 / 36 * L ^ 3 * Real.exp (decay₀ + (-L * (κ - decay₀ - 1) + κ)) := by
        rw [sizeConst, count₀, Real.exp_add decay₀]
        ring
    _ ≤ 54 / 36 * (6 * Real.exp (2 * (L - 1))) * Real.exp (-6 * (L - 1)) := by
        gcongr
    _ = 9 * Real.exp (-(4 * (L - 1))) := by
        rw [show 54 / 36 * (6 * Real.exp (2 * (L - 1))) * Real.exp (-6 * (L - 1)) =
          9 * (Real.exp (2 * (L - 1)) * Real.exp (-6 * (L - 1))) by ring, ← Real.exp_add,
          show 2 * (L - 1) + -6 * (L - 1) = -(4 * (L - 1)) by ring]
    _ ≤ 1 / 2 := by linarith

/-- `((7^400 : ℕ) : ℝ)^x = 7^(400 x)`. -/
theorem seven_pow_fourHundred_rpow (x : ℝ) :
    ((7 ^ 400 : ℕ) : ℝ) ^ x = (7 : ℝ) ^ (400 * x) := by
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7)]
  congr 1
  rw [show (400 : ℝ) = ((400 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow,
    Nat.cast_ofNat]

/-- **`L = 7^400` satisfies the printed conditions on the block factor** (RV87 F2): odd,
`L ≥ 13` (QED3.tex 31a47c5 l.13358, l.19444), `L ≥ 4^8` (l.11240); eq:constants-L
(l.20882–20891) at `ε̄ = 1/200`: `L^{1/8-3ε̄/2} = 7^47 ≥ 2400` (also l.9485),
`c_fl L^{-3/8+6ε̄} = c_fl 7^{-138} ≤ 1/16` (also l.13377, l.10187–10189), and the two `κ`-lines
for every `κ ≥ 7κ₀ + 7` (`constantsL_kappa_of_le`); and `c_fl ≥ 1`, `L^{-5/8} ≤ 1/4`
(l.13377), with `c_fl = 61 c_X K_pol`, `c_rb = c_X K_pol` (l.20875–20876). -/
theorem odd_and_constantsL_seven_pow_fourHundred :
    Odd (7 ^ 400 : ℕ) ∧ 13 ≤ (7 ^ 400 : ℕ) ∧ 4 ^ 8 ≤ (7 ^ 400 : ℕ) ∧
    (2400 : ℝ) ≤ ((7 ^ 400 : ℕ) : ℝ) ^ (1 / 8 - 3 / 2 * (1 / 200) : ℝ) ∧
    61 * sizeConst * count₀ * ((7 ^ 400 : ℕ) : ℝ) ^ (-3 / 8 + 6 * (1 / 200) : ℝ) ≤ 1 / 16 ∧
    (∀ κ : ℝ, 7 * decay₀ + 7 ≤ κ → κ ≤ ((7 ^ 400 : ℕ) : ℝ) * (κ - 6 * decay₀ - 4) - 1 ∧
      sizeConst * count₀ * ((7 ^ 400 : ℕ) : ℝ) ^ 3 *
        Real.exp (-((7 ^ 400 : ℕ) : ℝ) * (κ - decay₀ - 1) + κ) ≤ 1 / 2) ∧
    1 ≤ 61 * sizeConst * count₀ ∧ ((7 ^ 400 : ℕ) : ℝ) ^ (-5 / 8 : ℝ) ≤ 1 / 4 := by
  have hK : 61 * sizeConst * count₀ = 61 * 54 * (72 ^ 54 / 36) := by
    rw [sizeConst, count₀, exp_decay₀]
  have h7 : 7 ^ 1 ≤ 7 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h7' : (7 : ℝ) ≤ ((7 ^ 400 : ℕ) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).2 h7
    rwa [pow_one, Nat.cast_ofNat] at h
  refine ⟨Odd.pow ⟨3, by norm_num⟩,
    le_trans (by norm_num : 13 ≤ 7 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num)),
    le_trans (by norm_num : 4 ^ 8 ≤ 7 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num)),
    ?_, ?_, fun κ hκ ↦ constantsL_kappa_of_le h7' hκ, ?_, ?_⟩
  · rw [seven_pow_fourHundred_rpow,
      show (400 : ℝ) * (1 / 8 - 3 / 2 * (1 / 200)) = ((47 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  · rw [hK, seven_pow_fourHundred_rpow,
      show (400 : ℝ) * (-3 / 8 + 6 * (1 / 200)) = -((138 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  · rw [hK]
    norm_num
  · rw [seven_pow_fourHundred_rpow, show (400 : ℝ) * (-5 / 8) = -((250 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num

/-- **A closed instance of [NL1, prop:rgnl-scaled-correction] at `k = 0`** (RV87 F1, F2, F9; the
conjuncts (1)–(4) and (5′) of `exists_chargeCeiling_levelZeroScaledCorrection_spec`, every
hypothesis discharged together): at `L = 7^400`, which satisfies the printed conditions on `L`
(`odd_and_constantsL_seven_pow_fourHundred`), MBM1's reflection eigenbasis
(`exists_isReflectionEigenbasis`), `ε = 1/200`, `p₀ = 9` (l.20933), `κ = 9κ₀ + 7`, the domain
exponent `θ = 399/400` (`1 - ε < θ < 1`, l.9484), `ρ = 1/2`, `b_L = 1/L` and the standard weights
`(6, 6√2, 6√2, 6)` (eq:reg-standard-weights l.732–735), there are a block side `M = L^j`, `j ≥ 2`,
and a ceiling `ē > 0` such that for every charge `0 < e ≤ ē` with `e < 1` the box radius
`(-log e)^9` is positive and, for every volume `K' = L K''` with `K''` odd `≥ 13` (`ℓ/L`
admissible, l.9479–9480) and all data — `Γ` with the three relations (the source's `γ₅` among
them), every lattice mass `μ ≥ 0`, leg exponent `α ≥ 0`, antiperiodic character,
`‖m'‖ ≤ 8 e^{3/4-8ε}`, generator orders, the wall-connected polymer families and the weights
`h_0/4` — the five conjuncts hold. The range contains every printed-regime pair `(e, K')` at these
fixed parameters, in particular those with `ℓ ≥ M r_0` (l.11203–11205); the joint satisfiability
of `ℓ ≥ M r_0` with the printed charge conditions is not shown here. Every conjunct also holds for
the zero family (RV87 F3): this is not a nonvanishing statement. -/
theorem exists_levelZeroScaledCorrection_spec_instance (L : ℕ) [NeZero L] (hL : L = 7 ^ 400) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L))) ℝ
      (blockAxialKernel (Fin 3) L), IsReflectionEigenbasis b ∧
    ∃ M : ℕ, ∃ _ : NeZero M, (∃ j, 2 ≤ j ∧ M = L ^ j) ∧ ∃ ē : ℝ, 0 < ē ∧
    ∀ e : ℝ, 0 < e → e ≤ ē → e < 1 → 0 < (-Real.log e) ^ (9 : ℝ) ∧
    ∀ (K'' K' : ℕ) [NeZero K'], Odd K'' → 13 ≤ K'' → K' = L * K'' →
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (m : ℝ), 0 ≤ m → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * (1 / 200 : ℝ)) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ (9 : ℝ))]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + (1 / 200 : ℝ)) / 4)
            (ofLex g).1) →
        -- (1) `E_0^* ∈ K_1^{x,ℂ}` (l.12526–12528)
        restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
            (399 / 400 : ℝ)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * (1 / 200 : ℝ)))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * (1 / 200 : ℝ))))
          (levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) (ZMod.torusCast
              (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ (L : ℝ)⁻¹
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
            αχ m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳') ∈
          chamberActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e)
              (1 / 200 : ℝ) (399 / 400 : ℝ) (9 * decay₀ + 7)
            ((L : ℝ) * M) ∧
        -- (2) `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` (l.12529–12530)
        activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + (1 / 200 : ℝ))) (ofLex g).1)
                  (9 * decay₀ + 7) (size K')
          (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) (399 / 400 : ℝ)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * (1 / 200 : ℝ)))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * (1 / 200 : ℝ))))
          (levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) (ZMod.torusCast
              (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ (L : ℝ)⁻¹
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
            αχ m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳') ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * (1 / 200 : ℝ))) ∧
        -- (3) for real data, `E_0^* ∈ K_1^x` (l.12532)
        (Γ = chamberGammaFive → starRingEnd ℂ m' = m' →
          ∃ E ∈ chamberRealActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e)
              (1 / 200 : ℝ)
              (399 / 400 : ℝ) (9 * decay₀ + 7) ((L : ℝ) * M),
            E.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M
                ((L : ℝ) * M) (399 / 400 : ℝ) (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e)
                    (1 / 200 : ℝ) 1)
                (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
                (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3)
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * (1 / 200 : ℝ)))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * (1 / 200 : ℝ))))
              (levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ
                    (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e
                α αχ m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳')) ∧
        -- (4) eq:rgnl-coupling-Lipschitz on `Ball_0^x(1)` (l.12533–12541)
        (∀ m₂ : ℂ, ‖m'‖ ≤ e ^ (3 / 4 - 8 * (1 / 200 : ℝ)) → ‖m₂‖ ≤ e ^ (3 / 4 - 8 * (1 / 200 : ℝ)) →
          activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + (1 / 200 : ℝ))) (ofLex g).1)
                    (9 * decay₀ + 7) (size K')
            (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) (399 / 400 : ℝ)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3)
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * (1 / 200 : ℝ)))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * (1 / 200 : ℝ))))
            (levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ
                    (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e
                α αχ m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳' -
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ
                    (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e
                α αχ m₂ 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳') ≤
            ENNReal.ofReal (e ^ (1 / 4 - 6 * (1 / 200 : ℝ)) * (‖m' - m₂‖ / e ^ (3 / 4 - 8 *
                (1 / 200 : ℝ))))) ∧
        -- (5) the restriction to `𝒞 = 0` (l.12542–12543)
        restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
            (399 / 400 : ℝ)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3))
          (fun Y A ↦ levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
            (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ (L : ℝ)⁻¹
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳' Y (A, 0)) ∈
          chamberSingleActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e)
              (1 / 200 : ℝ) (399 / 400 : ℝ) (9 * decay₀ + 7)
            ((L : ℝ) * M) ∧
        activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + (1 / 200 : ℝ))) (ofLex g).1)
                  (9 * decay₀ + 7) (size K') Set.univ
          (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
              (399 / 400 : ℝ)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3))
          (fun Y A ↦ levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
            (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ (L : ℝ)⁻¹
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳' Y (A, 0))) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * (1 / 200 : ℝ))) ∧
        (Γ = chamberGammaFive → starRingEnd ℂ m' = m' →
          ∃ E ∈ chamberRealSingleActivitySpace (L * L ^ 0) (M * K') M K'
              ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) (399 / 400 : ℝ) (9 * decay₀ + 7)
                  ((L : ℝ) * M),
            E.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
                (399 / 400 : ℝ)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200 : ℝ) 3))
            (fun Y A ↦ levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
              (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ
                  (L : ℝ)⁻¹
              (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
              αχ m' 𝒳 b ((-Real.log e) ^ (9 : ℝ)) wl 𝒴 Λ 𝒳' Y (A, 0))) := by
  obtain ⟨h1, h13, -, -, -, hκL, -, -⟩ := odd_and_constantsL_seven_pow_fourHundred
  rw [← hL] at h1 h13 hκL
  obtain ⟨b, hb⟩ := exists_isReflectionEigenbasis (ι := Fin 3) h1
  have hL5 : 5 ≤ L := le_trans (by norm_num) h13
  have hd₀ : 0 ≤ decay₀ := decay₀_nonneg
  have hLκ := (hκL (9 * decay₀ + 7) (by linarith [decay₀_nonneg])).1
  have hw0 : ∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> simp
  have H := exists_chargeCeiling_levelZeroScaledCorrection_spec ![6, 6 * √2, 6 * √2, 6] (1 / 2)
    (by norm_num) (by norm_num) hw0 rfl (by linarith : 7 * decay₀ + 7 ≤ 9 * decay₀ + 7) L h1 hL5
    hLκ (bL := (L : ℝ)⁻¹) (by positivity) (θ := 399 / 400) (by norm_num) (by norm_num) hb
  have hpow : ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∃ j, 2 ≤ j ∧ M = L ^ j :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦ ⟨j, hj, rfl⟩)
  obtain ⟨M, hPM, j, hj2, hMj⟩ := (H.and hpow).exists
  have hM : NeZero M := ⟨by rw [hMj]; exact pow_ne_zero _ (NeZero.ne L)⟩
  obtain ⟨ē, hē, Hē⟩ := hPM (1 / 200) 9 (by norm_num) (by norm_num)
  refine ⟨b, hb, M, hM, ⟨j, hj2, hMj⟩, ē, hē, fun e he heē he1 ↦
    ⟨Real.rpow_pos_of_pos (neg_pos.2 (Real.log_neg he he1)) _, ?_⟩⟩
  intro K'' K' _ hK''o hK''13 hK' Γ hΓ hΓΓ hanti m hm α hα αχ hχ m' hm' _ _ _ 𝒳 𝒴 Λ 𝒳' h𝒳 h𝒴
    hΛ h𝒳' _ wl _ _ hwl
  have h13' : 13 ≤ K' := by
    rw [hK']
    exact hK''13.trans (Nat.le_mul_of_pos_left K'' (NeZero.pos L))
  have hodd : Odd K' := by
    rw [hK']
    exact h1.mul hK''o
  exact Hē e he heē Γ hΓ hΓΓ hanti K' m hm h13' hodd α hα αχ hχ m' hm' h𝒳 h𝒴 hΛ h𝒳' wl hwl

end AbelianGauge
