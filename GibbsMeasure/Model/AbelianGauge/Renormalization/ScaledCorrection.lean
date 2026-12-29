/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationActivity

/-!
# The connected logarithm at the small-charge choice and the scaled correction

**[NL1, Proposition 6.1] at its hypotheses.** NLM1 fixes `H_cl = 36 c_X² K₀² e^{1/4-5ε}`
(the bound eq:rgnl-F-bound of the localized fluctuation activity) and the small-charge choice
`c_S e^{1/4-5ε} ≤ 1`, `c_S = 10⁵ c_X⁵ K₀⁵ e^{6κ}`, with `κ ≥ 7κ₀ + 7`.
* `cluster_smallness_of_smallCharge`: these imply the three conditions eq:rgnl-cluster-smallness,
  `H_cl ≤ 1`, `4 H_cl K₀ c_X e^{3a₅} ≤ 1` and `z_S = 28 H₁ e^{κ₀} K₀ e^{3a₆} ≤ 1/2`, with
  `a₅ = κ - 3κ₀ - 2`, `a₆ = κ - 5κ₀ - 3`, `H₁ = 7 c_X K₀ e^{3a₅} H_cl`.
* `fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_smallCharge`: Proposition 6.1
  (eq:rgnl-log-identity, eq:rgnl-log-bound and the tail) under those hypotheses.

**The norm clause of [NL1, Proposition 8.1]** (prop:rgnl-scaled-correction).
`activityNorm_reblockFamily_fluctuationActivity_le` reduces it to Proposition 6.1 for the local
terms at every scaled connection pair: the scaled correction
`E^*(Y; ζ) = ∑_{X̄^L = LY} S_L E^#(X; ζ_L)` (`Extraction.reblockFamily` of
`fluctuationActivity`) has `‖E^*‖_{k+1} ≤ e^{1/4-6ε}` when
* the scaling `S_L = map f` does not inflate the generators, from the weights `h_k/4` to `h_{k+1}`;
* `L(κ - 6κ₀ - 4) - 1 ≥ κ`;
* `c_S L³ e^ε ≤ 1`.

The proof is NLM1's: eq:rgnl-log-bound at the rate `a₃ = κ - 5κ₀ - 4`, the reblock sum at the
rate `L(a₃ - κ₀) - 1` (`Extraction.sum_le_reblock_of_le_sub_one`), and
`c_X K₀ L³ c_S' H_cl = 504 c_X⁵ K₀⁵ e^{3κ} L³ e^{1/4-5ε} ≤ e^{1/4-6ε}`. RN1's printed rate
`L(κ' - κ₀ - 1)` (eq:polymer-reblock-sum) does not suffice under NLM1's rate condition.
The local terms are a free family `V`; the instance at the localized fluctuation activity `F` is
owed (AUDIT-2 M3).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §6 (Proposition 6.1,
  eq:rgnl-cluster-smallness, `H_cl` of eq:rgnl-F-bound), §8 (Proposition 8.1), §2
  (eq:rgnl-fixed-smallness).
* [RN1] *Relevant extraction and normalized contraction* (`RNM1.tex`), App. B.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven EuclideanSpace

namespace AbelianGauge

/-- **The small-charge choice gives the cluster smallness** ([NL1, eq:rgnl-cluster-smallness]):
for `H_cl = 36 c_X² K₀² t` with `c_S t ≤ 1`, `c_S = 10⁵ c_X⁵ K₀⁵ e^{6κ}`, `κ ≥ 7κ₀ + 7` and the
constants `c_X = 54`, `κ₀ = 54 log 72`, `K₀ = e^{κ₀}/36`. -/
theorem cluster_smallness_of_smallCharge {κ κ₀ K₀ c_X t H_cl : ℝ} (hcX : c_X = 54)
    (hκ₀ : κ₀ = 54 * Real.log 72) (hK₀ : K₀ = Real.exp κ₀ / 36) (hκ : 7 * κ₀ + 7 ≤ κ)
    (ht : 0 ≤ t) (hH : H_cl = 36 * c_X ^ 2 * K₀ ^ 2 * t)
    (hcS : 10 ^ 5 * c_X ^ 5 * K₀ ^ 5 * Real.exp (6 * κ) * t ≤ 1) :
    H_cl ≤ 1 ∧ 4 * H_cl * K₀ * c_X * Real.exp (3 * (κ - 3 * κ₀ - 2)) ≤ 1 ∧
      28 * (7 * c_X * K₀ * Real.exp (3 * (κ - 3 * κ₀ - 2)) * H_cl) * Real.exp κ₀ * K₀ *
        Real.exp (3 * (κ - 5 * κ₀ - 3)) ≤ 1 / 2 := by
  have hl : 0 ≤ Real.log 72 := Real.log_nonneg (by norm_num)
  have hκ₀0 : 0 ≤ κ₀ := by rw [hκ₀]; positivity
  have h36 : (36 : ℝ) ≤ Real.exp κ₀ := by
    have h1 : Real.log 36 ≤ κ₀ := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 36) (by norm_num : (36 : ℝ) ≤ 72)
      rw [hκ₀]
      nlinarith
    calc (36 : ℝ) = Real.exp (Real.log 36) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp κ₀ := Real.exp_le_exp.2 h1
  have hK1 : 1 ≤ K₀ := by
    rw [hK₀, le_div_iff₀ (by norm_num)]
    linarith
  have hK0 : 0 ≤ K₀ := by linarith
  have hE : 1 ≤ Real.exp (6 * κ) := Real.one_le_exp (by linarith)
  have hK2 : K₀ ^ 2 ≤ K₀ ^ 5 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK3 : K₀ ^ 3 ≤ K₀ ^ 5 := pow_le_pow_right₀ hK1 (by norm_num)
  have he₀ : Real.exp κ₀ = 36 * K₀ := by rw [hK₀]; ring
  subst hcX hH
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ ht) hcS
    calc (36 : ℝ) * 54 ^ 2 * K₀ ^ 2 ≤ 10 ^ 5 * 54 ^ 5 * K₀ ^ 5 := by
          nlinarith [sq_nonneg K₀]
      _ ≤ 10 ^ 5 * 54 ^ 5 * K₀ ^ 5 * Real.exp (6 * κ) :=
          le_mul_of_one_le_right (by positivity) hE
  · have hx : Real.exp (3 * (κ - 3 * κ₀ - 2)) ≤ Real.exp (6 * κ) :=
      Real.exp_le_exp.2 (by linarith)
    calc 4 * (36 * 54 ^ 2 * K₀ ^ 2 * t) * K₀ * 54 * Real.exp (3 * (κ - 3 * κ₀ - 2))
        = (144 * 54 ^ 3 * K₀ ^ 3 * Real.exp (3 * (κ - 3 * κ₀ - 2))) * t := by ring
      _ ≤ (10 ^ 5 * 54 ^ 5 * K₀ ^ 5 * Real.exp (6 * κ)) * t := by
          refine mul_le_mul_of_nonneg_right ?_ ht
          have : 144 * 54 ^ 3 * K₀ ^ 3 ≤ 10 ^ 5 * 54 ^ 5 * K₀ ^ 5 := by
            nlinarith [pow_nonneg hK0 3]
          exact mul_le_mul this hx (Real.exp_pos _).le (by positivity)
      _ ≤ 1 := hcS
  · have hy : Real.exp (3 * (κ - 3 * κ₀ - 2)) * Real.exp (3 * (κ - 5 * κ₀ - 3)) ≤
        Real.exp (6 * κ) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [he₀]
    calc 28 * (7 * 54 * K₀ * Real.exp (3 * (κ - 3 * κ₀ - 2)) * (36 * 54 ^ 2 * K₀ ^ 2 * t)) *
          (36 * K₀) * K₀ * Real.exp (3 * (κ - 5 * κ₀ - 3))
        = (254016 * 54 ^ 3 * K₀ ^ 5 *
            (Real.exp (3 * (κ - 3 * κ₀ - 2)) * Real.exp (3 * (κ - 5 * κ₀ - 3)))) * t := by ring
      _ ≤ (1 / 2 * (10 ^ 5 * 54 ^ 5 * K₀ ^ 5) * Real.exp (6 * κ)) * t := by
          refine mul_le_mul_of_nonneg_right ?_ ht
          have : 254016 * 54 ^ 3 * K₀ ^ 5 ≤ 1 / 2 * (10 ^ 5 * 54 ^ 5 * K₀ ^ 5) := by
            nlinarith [pow_nonneg hK0 5]
          exact mul_le_mul this hy (by positivity) (by positivity)
      _ = 1 / 2 * (10 ^ 5 * 54 ^ 5 * K₀ ^ 5 * Real.exp (6 * κ) * t) := by ring
      _ ≤ 1 / 2 := by linarith

section Logarithm

variable {Q N J Lb T : Type*} [Fintype Q] [LinearOrder Q] [AddCommGroup N] [Module ℂ N]
  [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (Q ×ₗ Fin 2) ⊕ J))]
  {Ω : Lb → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : Q → ℂˣ) [Fact (∀ j, 0 < w j)]
  [Fintype Lb] [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [NeZero n] [Fintype T]

/-- **[NL1, Proposition 6.1]** (prop:rgnl-cluster-logarithm) at its hypotheses: local terms
`V t ∈ fieldLocal (sup t)` on wall-connected supports with
`‖V t‖ ≤ H_cl e^{-(κ - 2κ₀ - 2) d_M(sup t)}`, `H_cl = 36 c_X² K₀² e^{1/4-5ε}`, the small-charge
choice `c_S e^{1/4-5ε} ≤ 1` and `κ ≥ 7κ₀ + 7`. Then `∫ dμ_I dμ̂ exp ∑_t V t = exp ∑_Y E^#(Y)`, the
series converge absolutely, `‖E^#(Y)‖ ≤ c_S' H_cl e^{-(κ - 5κ₀ - 4) d_M(Y)}` with
`c_S' = 14 c_X² K₀² e^{3κ}` on every polymer, and the tail of order `> N` is at most `2^{-N}`
times that bound. -/
theorem fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_smallCharge
    (hwW : 0 ≤ wW) (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2) (blk : Q → Fin 3 → ZMod n)
    (lblk : Lb → Fin 3 → ZMod n) {sup : T → Finset (Fin 3 → ZMod n)}
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (sup t : Set (Fin 3 → ZMod n))).Connected) (hsupi : Function.Injective sup)
    {V : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (Q ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))}
    (hV : ∀ t, V t ∈ fieldLocal b₂ w wW blk lblk (sup t)) {κ κ₀ K₀ c_X H_cl e ε : ℝ}
    (hcX : c_X = 54) (hκ₀ : κ₀ = 54 * Real.log 72) (hK₀ : K₀ = Real.exp κ₀ / 36)
    (hκ : 7 * κ₀ + 7 ≤ κ) (he : 0 ≤ e) (hH : H_cl = 36 * c_X ^ 2 * K₀ ^ 2 * e ^ (1 / 4 - 5 * ε))
    (hcS : 10 ^ 5 * c_X ^ 5 * K₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hVb : ∀ t, ‖V t‖ ≤
      H_cl * Real.exp (-(κ - 2 * κ₀ - 2) * (torusFreeTreeLength n (sup t)).toReal))
    {Λ : Finset (Finset (Fin 3 → ZMod n))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (Y : Set (Fin 3 → ZMod n))).Connected) :
    fieldGaussianIntegral b₂ w wW ν μ (NormedSpace.exp (∑ t, V t)) =
        NormedSpace.exp (∑ X ∈ (Λ.biUnion id).powerset,
          fluctuationLogarithm b₂ w wW ν μ sup V Λ X) ∧
      (∀ X, Summable fun k ↦ ‖localClusterTerm (cubeWallGraph (Fin 3) (ZMod n)).overlapGraph id
        (fun Y ↦ fieldGaussianIntegral b₂ w wW ν μ (mayerActivity (cubeWallGraph (Fin 3) (ZMod n))
          sup (fun t ↦ NormedSpace.exp (V t) - 1) Y)) Λ X k‖) ∧
      ∀ X : Finset (Fin 3 → ZMod n),
        ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected →
        ‖fluctuationLogarithm b₂ w wW ν μ sup V Λ X‖ ≤
            14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl *
              Real.exp (-(κ - 5 * κ₀ - 4) * (torusFreeTreeLength n X).toReal) ∧
          ∀ N : ℕ, ∑' k, ‖localClusterTerm (cubeWallGraph (Fin 3) (ZMod n)).overlapGraph id
            (fun Y ↦ fieldGaussianIntegral b₂ w wW ν μ
              (mayerActivity (cubeWallGraph (Fin 3) (ZMod n)) sup
                (fun t ↦ NormedSpace.exp (V t) - 1) Y)) Λ X (k + (N + 1))‖ ≤
            (2 : ℝ)⁻¹ ^ N * (14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl *
              Real.exp (-(κ - 5 * κ₀ - 4) * (torusFreeTreeLength n X).toReal)) := by
  have ht := Real.rpow_nonneg he (1 / 4 - 5 * ε)
  obtain ⟨h1, h2, h3⟩ := cluster_smallness_of_smallCharge hcX hκ₀ hK₀ hκ ht hH hcS
  have hκ₀0 : 0 ≤ κ₀ := by rw [hκ₀]; exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hH0 : 0 ≤ H_cl := by rw [hH]; exact mul_nonneg (by positivity) ht
  exact fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm b₂ w wW ν μ hwW hν blk lblk
    hsupc hsupi hV hcX hκ₀ hK₀ hH0 hVb (by linarith) h1 h2 h3 hΛ

end Logarithm

section Scaled

open Extraction Polymer

variable {Q G J Lb T : Type*} [Fintype Q] [LinearOrder Q] [Fintype G] [LinearOrder G] [Fintype J]
  [LinearOrder J] (w : G → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (Q ×ₗ Fin 2) ⊕ G))]
  {Ω : Lb → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : Q → ℂˣ) [Fact (∀ j, 0 < w j)]
  [Fintype Lb] [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {L N' : ℕ} [NeZero L] [NeZero N'] [Fintype T]

/-- **Reduction of the norm clause of [NL1, Proposition 8.1]** (prop:rgnl-scaled-correction) to
Proposition 6.1 for the local terms at the scaled connection pairs (the instance at the localized
fluctuation activity `F` is owed: AUDIT-2 M3). Let the local terms `V ζ_L t` satisfy the
hypotheses of `fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_smallCharge` at
every `ζ ∈ dom'`. Suppose the scaling `S_L = map f` does not inflate the generators (from the
weights `h_k/4` to `h_{k+1}`), `L(κ - 6κ₀ - 4) - 1 ≥ κ` and `c_S L³ e^ε ≤ 1`. Then the scaled
correction `E^*(Y; ζ) = ∑_{X̄^L = LY} S_L E^#(X; ζ_L)` has `‖E^*‖_{k+1} ≤ e^{1/4-6ε}`. -/
theorem activityNorm_reblockFamily_fluctuationActivity_le {D D' : Type*} [NormedAddCommGroup D']
    [NormedSpace ℂ D'] (scale : D' → D) {dom' : Set D'} (hwW : 0 ≤ wW)
    (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2) (blk : Q → Fin 3 → ZMod (L * N'))
    (lblk : Lb → Fin 3 → ZMod (L * N')) {sup : T → Finset (Fin 3 → ZMod (L * N'))}
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce
      (sup t : Set (Fin 3 → ZMod (L * N')))).Connected) (hsupi : Function.Injective sup)
    {V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (Q ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))}
    (hV : ∀ ζ ∈ dom', ∀ t, V (scale ζ) t ∈ fieldLocal (Pi.basisFun ℂ G) w wW blk lblk (sup t))
    {κ e ε : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hVb : ∀ ζ ∈ dom', ∀ t, ‖V (scale ζ) t‖ ≤
      36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
        Real.exp (-(κ - 2 * decay₀ - 2) * size (L * N') (sup t)))
    {Λ : Finset (Finset (Fin 3 → ZMod (L * N')))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce
      (Y : Set (Fin 3 → ZMod (L * N')))).Connected)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * N')))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce
      (X : Set (Fin 3 → ZMod (L * N')))).Connected)
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) {w' : J → ℝ} (hw' : 0 ≤ w')
    (hf : ∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
      (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ G g))) ≤ w g)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1)
    (hcSL : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε ≤ 1) :
    activityNorm w' κ (size N') dom' (reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L N')) f
      scale (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V Λ)) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
  classical
  have hsc : (0 : ℝ) ≤ sizeConst := by norm_num [sizeConst]
  have hc0 : 0 ≤ count₀ := by rw [count₀]; positivity
  have hκ₀0 : 0 ≤ decay₀ := by
    rw [decay₀]; exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hpow := Real.rpow_nonneg he.le (1 / 4 - 6 * ε)
  have hε := Real.rpow_pos_of_pos he ε
  have hbound : ∀ ζ ∈ dom', ∀ X : Finset (Fin 3 → ZMod (L * N')),
      ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce (X : Set (Fin 3 → ZMod (L * N')))).Connected →
      ‖fluctuationLogarithm (Pi.basisFun ℂ G) w wW ν μ sup (V (scale ζ)) Λ X‖ ≤
        14 * sizeConst ^ 2 * count₀ ^ 2 * Real.exp (3 * κ) *
          (36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε)) *
            Real.exp (-(κ - 5 * decay₀ - 4) * size (L * N') X) := fun ζ hζ X hX ↦
    ((fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_smallCharge
      (Pi.basisFun ℂ G) w wW ν μ hwW hν blk lblk hsupc hsupi (hV ζ hζ) (c_X := sizeConst)
      (κ₀ := decay₀) (K₀ := count₀) rfl rfl rfl hκ he.le rfl hcS (hVb ζ hζ) hΛ).2.2 X hX).1
  refine activityNorm_reblockFamily_le 𝒳 _ f scale _ hw' hpow fun Y ζ hζ ↦ ?_
  have hrate : κ ≤ L * ((κ - 5 * decay₀ - 4) - decay₀) - 1 := by
    have : (L : ℝ) * ((κ - 5 * decay₀ - 4) - decay₀) = L * (κ - 6 * decay₀ - 4) := by ring
    linarith
  have hsum := sum_le_reblock_of_le_sub_one h𝒳 Y
    (t := fun X ↦ weightedCoeffNorm (Pi.basisFun ℂ J) w'
      (ExteriorAlgebra.map f (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V Λ X (scale ζ))))
    (a := 14 * sizeConst ^ 2 * count₀ ^ 2 * Real.exp (3 * κ) *
      (36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε)))
    (by positivity) (by linarith) hrate fun X hX _ ↦ (weightedCoeffNorm_map_le hw' hf _).trans (by
      rw [fluctuationActivity, ← WeightedEven.norm_def]
      exact hbound ζ hζ X (h𝒳 X hX))
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have hsplit : e ^ (1 / 4 - 5 * ε) = e ^ (1 / 4 - 6 * ε) * e ^ ε := by
    rw [← Real.rpow_add he]
    ring_nf
  have h36 : Real.exp (3 * κ) ≤ Real.exp (6 * κ) := Real.exp_le_exp.2 (by linarith)
  have hA : 0 ≤ sizeConst ^ 5 * count₀ ^ 5 * (L : ℝ) ^ 3 * e ^ ε := by positivity
  calc sizeConst * count₀ * (L : ℝ) ^ 3 * (14 * sizeConst ^ 2 * count₀ ^ 2 *
        Real.exp (3 * κ) * (36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε)))
      = (504 * (sizeConst ^ 5 * count₀ ^ 5 * L ^ 3 * e ^ ε) * Real.exp (3 * κ)) *
          e ^ (1 / 4 - 6 * ε) := by rw [hsplit]; ring
    _ ≤ (10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε) *
          e ^ (1 / 4 - 6 * ε) := by
        refine mul_le_mul_of_nonneg_right ?_ hpow
        nlinarith [mul_le_mul_of_nonneg_left h36 hA, Real.exp_pos (3 * κ)]
    _ ≤ e ^ (1 / 4 - 6 * ε) := by nlinarith

end Scaled

end AbelianGauge
