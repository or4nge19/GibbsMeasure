/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerTunedLawComparisonClassTop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerTunedTwistAverage
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairJunctionReference
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairFixedPoint

/-!
# The good pair of Proposition 6.2 at the tuned pair of a class top

QED3_supplement.tex 4c4750b, proof of Proposition 6.2: Steps 6, 7 and 9 (l.5252–5310,
l.5343–5358) and the clause `(3/4) ϖ μ̄(𝒢ᶜ) ≤ c_⋆/16` of Step 10 (l.5367), joined at the data of
the anchor `eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair` (TowerTunedAnchor.lean)
at `p_0 = 9`: the class top `m̄ = L^{-i}`, `v_K = -log(e L^{i/2})`, `K = N + i`, `T = n + i_0`,
the stop level `k_⋆ = j + 1`. This file owns

* `AbelianGauge.eventually_exists_chamberTunedPair_stop_ae_isUnit_det`: `det B` is a unit almost
  everywhere on the box at every coclosed `A` of mean zero with `|dA|_∞ ≤ r_1 ≤ 1` and every
  `θ` (the null singular set of Step 1 (i), l.5160–5162), and its WITNESS at a nonzero field;
* `AbelianGauge.eventually_mul_cube_exceptional_bound_stopLevel_le`: the exceptional bound of
  Step 6 times a constant is below any positive number at the stop level, for large `N`;
* `AbelianGauge.eventually_exists_pair_chamberTunedPair_stop_compl_towerLandauGood_le`: Steps 6
  and 7 with the law matching: a pair `(θ, A)` of the print's set `𝖭` with
  `𝖯^{0,A'}(𝒢ᶜ) ≤ W j_1 n³ e^{-(2κ_1/κ_∞) v_0^{6 p_0}}`, `W ≥ 0` not depending on `N`;
* `AbelianGauge.eventually_exists_chamberTunedPair_goodPair`: the premise `hgood` of the anchor,
  in its form, at `p_0 = 9`, with no premise; its content is ONE bound (the numbers `ϖμ`, `P₀`
  of the binder are existential and untied, see its docstring);
* `AbelianGauge.eventually_exists_neg_mul_sq_le_chamberTunedPair`: the anchor of
  Proposition 6.2 (a) at the tuned pair at `p_0 = 9` (the premise `hanchor` of
  `eventually_exists_chamberTunedPair_half_le_of_anchor_junction`), with no premise;
* `AbelianGauge.eventually_exists_chamberTunedPair_half_le`: the lower half of QCM1
  Theorem 6.1 (a) at the native tuned pair, at the constants of (J)
  (`eventually_exists_chargeCeiling_chamberTunedPair_junction`), with no premise;
* `AbelianGauge.eventually_exists_chamberTunedPair_half_le_fixedPoint`: the lower half joined
  with the identification of the pair: on the whole range of the bound the bounded pair is the
  pair of the unique fixed point of eq:rgfl-fixed-point-map, with no premise, and its JOINT
  WITNESS at `L = 3^800`, `ρ = 1/2`;
* `AbelianGauge.eventually_exists_neg_mul_sq_le_chamberTunedPair_fixedPoint`: the anchor joined
  with the identification of the pair in the same way, with no premise, and its JOINT WITNESS.

THE PAIR OF THE ANCHOR AND OF THE LOWER HALF is `chamberTunedPair`, the fixed-point pair of the
truncated step maps `chamberFlowStep` (label RV115-c, TunedPair.lean). It is the print's `P_N(e)`
by the identification `eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint`
(TunedPairFixedPoint.lean), in that theorem's existential frame (a threshold on the block
exponent, a ceiling on `e √h`, `N + log_L h ≥ 3`); the identification uses RV115-c (a), the
window estimates for `chamberFlowStep` (`exists_chargeCeiling_chamberFlowStep_window_of_rate`),
and (b), on the unit ball below the stop the step maps are the one-connection outputs, members of
`K_{j+1}` (`exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate`); both are theorems. The
last two statements of this file, `eventually_exists_chamberTunedPair_half_le_fixedPoint` and
`eventually_exists_neg_mul_sq_le_chamberTunedPair_fixedPoint`, join that frame with the range
`e ≤ (m̄/(4C))^{1/2}`, `N ≥ N₁(e)` of the lower half (`C`, `N₁` enlarged) and with the range
`e L^{i/2} ≤ ē`, `N ≥ N_A(e, i)` of the anchor (`ē` the least of the two ceilings, `N_A`
enlarged): on these ranges the bounds hold and the pair is the pair of the identification. NOT
decided here: whether the first component of the pair is different from zero at some datum (both
inequalities also hold for `m₀ = 0`).

Step 9 enters through `eventually_exists_chamberTunedPair_stop_law_le_add_three_mul`, which
departs from the print's route (no comparison with `det D_{k⋆}(c_θ)`, l.5348); so do the good
pair, the anchor, the lower half and the two joined statements. Nothing here is a claim about a
mass gap.

## References

* QED3_supplement.tex 4c4750b: l.4879–4886, l.4911–4912, l.4957–4964, l.5130–5136, l.5144,
  l.5160–5174, l.5252–5310, l.5343–5358, l.5367.
* QED3.tex 31a47c5: `P_N(e)` l.13738–13747, the construction l.13669–13701.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- WEAKER than the print, said first: the class tops `m̄ = L^{-i}`, the eventual block exponent
`n` and `r = 2`. **The singular set of the blocked operator is null at the tuned pair of a class
top** (QED3_supplement.tex 4c4750b l.5160–5162, Proposition 6.2, proof, Step 1 (i): "the null
set `{det B = 0}`"; the hypothesis `hU` of `setIntegral_indicator_re_fineWeight_div_eq_det`), in
the letters of the anchor `eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair`, at
every `p_0 ≥ 1`: eventually in `n` there is a ceiling `ē > 0` such that for `e L^{i/2} ≤ ē`,
every cutoff `N + i ≥ 3`, at the stop level `k_⋆ = j + 1` of `P_N(e)` at the class top, for every
`r_1 ∈ [0, 1]`, every `θ` and every coclosed `A` of mean zero with `|dA|_∞ ≤ r_1`, `det B` is a
unit for almost every point of the box, `B` the blocked operator of the tower at the field
`c_{k⋆} (A + c_θ)`, `c_θ = θ/(e_⋆ ℓ_⋆)` (the field of `hgood`, by `smul_add`). No premise and no
sign condition on the lattice mass. Proof: the weight `∫_S |det B|` is positive
(`exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd`, Step 1 (ii), at a
ceiling of the terminal ceiling set), so `det B` is nonzero at one point, and the zero set of
`det B` is then null (`ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis`). -/
theorem eventually_exists_chamberTunedPair_stop_ae_isUnit_det {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α) (p0 : ℝ)
    (hp0 : 1 ≤ p0) :
    ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * √((L : ℝ) ^ i) ≤ ē → ∀ N : ℕ, 3 ≤ N + i →
      let x : ℝ := ((L : ℝ) ^ i)⁻¹
      let v : ℝ := -Real.log (e * √((L ^ i : ℕ) : ℝ))
      let T := n + depthSizeExp L 2 v 0
      ∀ j : ℕ, j + 1 = stopLevel L n 2 T (N + i) v →
      let k := j + 1
      let Ns := L * (L ^ n * chamberFlowSide L n T (N + i) k)
      let q := Real.exp (-depthLogCharge L v (N + i))
      let es := Real.exp (-depthLogCharge L v (N + i - k))
      let μN := depthMass L x (N + i) +
        (chamberTunedFlowPair L n T (N + i) v ε α κd ρ bE x p0 2).1
      let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
      let S := towerBox (Fin 3) L (κ := κb) k Ns
        (fun t : Fin k ↦ depthLogCharge L v (N + i - (j - (t : ℕ))) ^ p0)
      let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb Ns k ↦ gaussianReal 0 1
      let ζ : (TowerBasisIndex (Fin 3) L κb Ns k → ℝ) → TowerFluct (Fin 3) L Ns k :=
        fun z a l ↦ towerFluctOfBasis (Fin 3) L bE k Ns z ⟨a, l⟩
      ∀ r₁ : ℝ, 0 ≤ r₁ → r₁ ≤ 1 → ∀ θ : Fin 3 → ℝ,
      ∀ A : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) → ℝ,
        LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 → (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) →
        (∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ r₁) →
        let tw := fun a : Fin 3 ↦ θ a / (es * (Ns : ℝ))
        ∀ᵐ z ∂(ν.restrict S), IsUnit (towerBlockedOperator L chamberGamma w ρ k Ns q
          (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
          (towerCurlScale L (Fin 3) k • (A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
            tw l.dir)) (ζ z)).det := by
  obtain ⟨CP, γP, -, -, 𝒮, h𝒮, HV⟩ :=
    exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd hρ hρ1 hα0 hα1
  have hL1n : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have hC0 : 1 ≤ terminalCalibConst CP γP 𝒮 1 :=
    one_le_terminalCalibConst CP γP (zero_le_one.trans h𝒮) one_pos
  filter_upwards [HV L hL bE hbE hLfl κd hκd1 hκd2 ε hε hε1 hεα p0] with n hn
  obtain ⟨ē₁, hē₁, HA⟩ := hn
  -- a ceiling of the terminal ceiling set at `C₀ = terminalCalibConst C_P γ_P 𝒮 1`
  obtain ⟨V₁, -, he'⟩ := exists_min_mem_terminalCeilingSet_of_one_le hε
    (show ε ≤ orderedEpsilon from hε1) (by omega : 2 ≤ L) (M := (L : ℝ) ^ n)
    (one_le_pow₀ hL1.le) hC0 orderedKZero 0 (gammaSigma := 1) one_pos (eBar0 := 1) one_pos
  refine ⟨min ē₁ (min 1 (min (1 / 3) (Real.exp (-V₁)))), lt_min hē₁ he'.1, ?_⟩
  intro e he i hei N hNi x v T j hj k Ns q es μN w S ν ζ r₁ hr0 hr1 θ A hdiv hmean hcurl tw
  have hx0 : (0 : ℝ) < x := inv_pos.2 (pow_pos hL0 i)
  have hev : Real.exp (-v) = e * √((L : ℝ) ^ i) := by
    change Real.exp (-(-Real.log (e * √((L ^ i : ℕ) : ℝ)))) = _
    rw [neg_neg, Real.exp_log (mul_pos he (Real.sqrt_pos.2
      (Nat.cast_pos.2 (pow_pos (NeZero.pos L) i)))), Nat.cast_pow]
  have hvK : Real.exp (-v) ≤ min 1 (min (1 / 3) (Real.exp (-V₁))) :=
    hev.trans_le (hei.trans (min_le_right _ _))
  obtain ⟨-, h8K, -, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  have hv0 : 0 < v := by linarith only [h8K]
  have hT : depthSizeIndex L n 2 T v 0 ≤ 0 := by
    change depthSizeIndex L n 2 (n + depthSizeExp L 2 v 0) v 0 ≤ 0
    simp only [depthSizeIndex]
    omega
  have hK : stopDepth L n 2 T v < N + i :=
    stopDepth_lt_of_three_le hL1n hv0 hscale (Or.inl rfl) hNi
  have hstop : Real.exp (-depthLogCharge L v (N + i - stopLevel L n 2 T (N + i) v)) ≤ ē₁ :=
    (Real.exp_le_exp.2 (neg_le_neg (le_depthLogCharge hL1n.le _))).trans
      (hev.trans_le (hei.trans (min_le_left _ _)))
  have hlog : v ≤ depthLogCharge L v (N + i - (j + 1)) := le_depthLogCharge hL1n.le _
  have hP : r₁ ≤ depthLogCharge L v (N + i - (j + 1)) ^ 19 :=
    hr1.trans (one_le_pow₀ (by linarith only [hlog, h8K]))
  obtain ⟨hAs, hdm, hsup⟩ := coclosed_mem_terminalSmall_and_abs_le hdiv hmean hcurl
  -- the weight `∫_S |det B|` of Step 1 (ii) is positive
  have hI := (HA (CF := 𝒮) (γF := 1) le_rfl one_pos (by norm_num) T (N + i) v x 1 0 1 _ le_rfl
    zero_le_one he' hvK hT hK hp0 hx0 hstop j hj r₁ hr0 hP θ A hAs hdm hsup).2.2.2.2.2.1
  -- so `det B` is nonzero at one point, and its zero set is null
  have hex : ∃ z₀ : TowerBasisIndex (Fin 3) L κb Ns k → ℝ,
      (towerBlockedOperator L chamberGamma w ρ k Ns q
        (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
        (towerCurlScale L (Fin 3) k • (A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
          tw l.dir)) (ζ z₀)).det ≠ 0 := by
    by_contra hcon
    exact hI.ne' (setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦
      (congrArg norm (not_not.1 (not_exists.1 hcon z))).trans norm_zero)
  obtain ⟨z₀, hz₀⟩ := hex
  exact ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis L chamberGamma w ρ bE k Ns q
    (fun _ ↦ Real.pi / q) μN _ _ hz₀

/-- WITNESS (the hypotheses of `eventually_exists_chamberTunedPair_stop_ae_isUnit_det` met
together at a NONZERO coclosed field with nonzero curvature, at the letters of the anchor):
eventually in `n`, below the same ceiling, at every class top and cutoff and at the stop level,
there is a coclosed `A ≠ 0` of mean zero with `|dA|_∞ ≤ 1`
(`exists_ne_zero_divergence_eq_zero_abs_curl_le`; the unit side `ℓ_⋆` exceeds `1`), and for
every `θ` the conclusion holds at it (`r_1 = 1`). -/
example {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α) (p0 : ℝ)
    (hp0 : 1 ≤ p0) :
    ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * √((L : ℝ) ^ i) ≤ ē → ∀ N : ℕ, 3 ≤ N + i →
      let x : ℝ := ((L : ℝ) ^ i)⁻¹
      let v : ℝ := -Real.log (e * √((L ^ i : ℕ) : ℝ))
      let T := n + depthSizeExp L 2 v 0
      ∀ j : ℕ, j + 1 = stopLevel L n 2 T (N + i) v →
      let k := j + 1
      let Ns := L * (L ^ n * chamberFlowSide L n T (N + i) k)
      let q := Real.exp (-depthLogCharge L v (N + i))
      let es := Real.exp (-depthLogCharge L v (N + i - k))
      let μN := depthMass L x (N + i) +
        (chamberTunedFlowPair L n T (N + i) v ε α κd ρ bE x p0 2).1
      let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
      let S := towerBox (Fin 3) L (κ := κb) k Ns
        (fun t : Fin k ↦ depthLogCharge L v (N + i - (j - (t : ℕ))) ^ p0)
      let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb Ns k ↦ gaussianReal 0 1
      let ζ : (TowerBasisIndex (Fin 3) L κb Ns k → ℝ) → TowerFluct (Fin 3) L Ns k :=
        fun z a l ↦ towerFluctOfBasis (Fin 3) L bE k Ns z ⟨a, l⟩
      ∃ A : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) → ℝ, A ≠ 0 ∧
        LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 ∧ (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) ∧
        (∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ 1) ∧
      ∀ θ : Fin 3 → ℝ,
        let tw := fun a : Fin 3 ↦ θ a / (es * (Ns : ℝ))
        ∀ᵐ z ∂(ν.restrict S), IsUnit (towerBlockedOperator L chamberGamma w ρ k Ns q
          (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
          (towerCurlScale L (Fin 3) k • (A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
            tw l.dir)) (ζ z)).det := by
  filter_upwards [eventually_exists_chamberTunedPair_stop_ae_isUnit_det hρ hρ1 L hL hLfl hα0 hα1
    bE hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0] with n hn
  obtain ⟨ē, hē, H⟩ := hn
  refine ⟨ē, hē, fun e he i hei N hNi ↦ ?_⟩
  intro x v T j hj k Ns q es μN w S ν ζ
  have hL1n : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hN2 : 1 < Ns := by
    have h1 : 1 ≤ L ^ n * chamberFlowSide L n T (N + i) (j + 1) := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (pow_ne_zero _ (NeZero.ne L))
        (NeZero.ne (chamberFlowSide L n T (N + i) (j + 1))))
    change 1 < L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1))
    calc 1 < L := hL1n
      _ = L * 1 := (mul_one L).symm
      _ ≤ L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1)) := Nat.mul_le_mul_left L h1
  obtain ⟨A, hA0, hdiv, hmean, hcurl⟩ :=
    exists_ne_zero_divergence_eq_zero_abs_curl_le Ns hN2 (t := 1) one_pos
  exact ⟨A, hA0, hdiv, hmean, hcurl, fun θ ↦
    H e he i hei N hNi j hj 1 zero_le_one le_rfl θ A hdiv hmean hcurl⟩

/-- **The exceptional bound of Step 6 times a constant is small at the stop level, for large
`N`** (QED3_supplement.tex 4c4750b l.5367, the clause `(3/4) ϖ μ̄(𝒢ᶜ) ≤ c_⋆/16` "for large
`N`"; l.5265–5267): on the top torus `T = n + i_0` of the charge `v_K = v` (the scale condition
and `v > 0`), the stop depth `s_⋆` does not depend on the cutoff `K = N + i`, and for `K ≥ 3` the
stop level is `k_⋆ = K - s_⋆` (`stopLevel_eq`); so for a fixed terminal side `M`, every real `W`
and `a > 0`, `c > 0`, `p_0 ≥ 1`: for all large `N` and the stop level `k_⋆ = j + 1`,
`W j_1 (L^{k⋆} M)³ e^{-a v_0^{6 p_0}} ≤ c`, with `v_0 = v̂_K` and `j_1 = ⌈2 p_0 log_L v_0⌉`.
Proof: `tendsto_cube_exceptional_bound_depthLogCharge` at the terminal log-charge `v̂_{s⋆}`,
since `v̂_K = v̂_{s⋆} + (k_⋆/2) log L`. -/
theorem eventually_mul_cube_exceptional_bound_stopLevel_le {L : ℕ} (hL : 1 < L) {v : ℝ}
    (hv : 0 < v) (hscale : ∀ x ≥ v, (1 + 3 * Real.log L / (2 * x)) ^ 2 < L) (n i : ℕ) {p0 : ℝ}
    (hp0 : 1 ≤ p0) (M : ℕ) [NeZero M] (W : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, j + 1 = stopLevel L n 2 (n + depthSizeExp L 2 v 0) (N + i) v →
      W * ((⌈2 * p0 * Real.logb L (depthLogCharge L v (N + i))⌉₊ : ℝ) *
        (towerSize L M (j + 1) : ℝ) ^ 3 *
        Real.exp (-(a * depthLogCharge L v (N + i) ^ (6 * p0)))) ≤ c := by
  have hT : depthSizeIndex L n 2 (n + depthSizeExp L 2 v 0) v 0 ≤ 0 := by
    simp only [depthSizeIndex]
    omega
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = stopDepth L n 2 (n + depthSizeExp L 2 v 0) v := ⟨_, rfl⟩
  have ht := (tendsto_cube_exceptional_bound_depthLogCharge (N := M) hL (depthLogCharge L v s)
    (p := p0) (a := a) (by linarith only [hp0]) ha).const_mul W
  rw [mul_zero] at ht
  have hlin : Tendsto (fun N : ℕ ↦ N + i - s) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b + s, fun N hN ↦ by omega⟩
  have hadd : ∀ t : ℕ, depthLogCharge L (depthLogCharge L v s) t = depthLogCharge L v (s + t) :=
    fun t ↦ by
      simp only [depthLogCharge]
      push_cast
      ring
  filter_upwards [(tendsto_order.1 (ht.comp hlin)).2 c hc, eventually_ge_atTop 3]
    with N hN hN3 j hj
  have hK : stopDepth L n 2 (n + depthSizeExp L 2 v 0) v < N + i :=
    stopDepth_lt_of_three_le hL hv hscale (Or.inl rfl) (by omega)
  have hk : j + 1 = N + i - s := by
    rw [hs]
    exact hj.trans (stopLevel_eq hL hv hscale hT hK).1
  have hsK : s ≤ N + i := by
    rw [hs]
    exact hK.le
  have hv₀ : depthLogCharge L v (N + i) =
      depthLogCharge L (depthLogCharge L v s) (N + i - s) := by
    rw [hadd, Nat.add_sub_cancel' hsK]
  rw [hk, hv₀]
  exact hN.le

/-- WITNESS (the hypotheses of `eventually_mul_cube_exceptional_bound_stopLevel_le` at
non-constant data): `L = 3`, `v = 40` (above the scale threshold, `(1 + 3 log 3/80)² < 3`),
`n = 2`, `i = 1`, `p_0 = 9`, the terminal side `M = 39`, `W = 5`, `a = 1/7`, `c = 1/3`. -/
example := eventually_mul_cube_exceptional_bound_stopLevel_le (L := 3) (by norm_num)
  (v := 40) (by norm_num) (fun x hx ↦ by
    have hx0 : (0 : ℝ) < x := by linarith
    have hl : Real.log 3 < 2 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
      linarith
    have hl0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hq : 3 * Real.log 3 / (2 * x) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * x)]
      linarith
    have hq0 : 0 ≤ 3 * Real.log 3 / (2 * x) := div_nonneg (by linarith) (by linarith)
    have h2 : (1 + 3 * Real.log 3 / (2 * x)) ^ 2 ≤ (1 + 1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3]
    linarith) 2 1 (p0 := 9) (by norm_num) 39 5 (a := 1 / 7) (c := 1 / 3) (by norm_num)
  (by norm_num)

/-- WEAKER than the print, said first: the factor `W` is existential (it is the print's `ϖ` of
l.5305–5307 at the stop data, or `0` where that number is negative; it does not depend on the
cutoff `N`; the statement with the explicit `ϖ` and the twist average `μ̄` is
`exists_constants_twistAverage_measure_step_seven_of_mem_terminalCeilingSet_wilson`);
`p_0 = 9` (the exponent of the carrier's Step 7); the pair is stated in the superset
`|θ_a - π| ≤ r_1` of the print's `θ ∈ [π - r_1, π]³`; the class tops `m̄ = L^{-i}`, the eventual
block exponent `n` and `r = 2`.
**Steps 6 and 7 of Proposition 6.2 at the tuned pair of a class top, with the law matching**
(QED3_supplement.tex 4c4750b l.5252–5310; l.5144, l.5160–5174, l.5344), in the letters of the
anchor `eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair` at `p_0 = 9`: eventually
in `n` there is a ceiling `ē > 0` such that for `e L^{i/2} ≤ ē` there is `W ≥ 0` such that for
every cutoff `N + i ≥ 3`, at the stop level `k_⋆ = j + 1` with the cutoff clause
`2 j_1 ≤ k_⋆`, some pair `(θ, A)` (`A` coclosed of mean zero with `|dA|_∞ ≤ r_1`, at the
print's radius `r_1`, l.5133–5136, l.5292) satisfies
`𝖯^{0,A'}(𝒢ᶜ) ≤ W j_1 n³ e^{-(2 κ_1/κ_∞) v_0^{6 p_0}}`, `n = L^{k⋆} ℓ_⋆`, where
`𝖯^{0,A'}(𝒢ᶜ) = (∫_S 1_{𝒢ᶜ} Re(det B det 𝒟)) / Re ∫_S det B det 𝒟` is the number `P₀` of
`eventually_exists_chamberTunedPair_stop_law_le_add_three_mul` at `G = 𝒢`, the Landau good
event of `hgood`, and `κ_∞` is the supremum of the weighted column sums over the sides
`L M t`. Proof: Step 7 at `𝓑 = 𝒢ᶜ` and the radius `r_1 ∈ (0, 1]`, at a ceiling of the terminal
ceiling set; the law matching `setIntegral_indicator_re_fineWeight_div_eq_det` under
`eventually_exists_chamberTunedPair_stop_ae_isUnit_det`; Step 6 for the Step 7 measure
(`twistAverage_compl_towerLandauGood_le`; the side is `ℓ_⋆ = L M K'` with `K'` odd and at least
`13`); the factor read at the stop depth: `k_⋆ = K - s_⋆`, `ℓ_⋆ = L^{T + s⋆}`,
`L^{k⋆} μ_K = μ̂_{s⋆}`. -/
theorem eventually_exists_pair_chamberTunedPair_stop_compl_towerLandauGood_le {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α)
    (p0 : ℝ) (hp9 : p0 = ((9 : ℕ) : ℝ)) :
    ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * √((L : ℝ) ^ i) ≤ ē →
      let x : ℝ := ((L : ℝ) ^ i)⁻¹
      let v : ℝ := -Real.log (e * √((L ^ i : ℕ) : ℝ))
      let T := n + depthSizeExp L 2 v 0
      ∃ W : ℝ, 0 ≤ W ∧ ∀ N : ℕ, 3 ≤ N + i →
      ∀ j : ℕ, j + 1 = stopLevel L n 2 T (N + i) v →
      let k := j + 1
      let Ns := L * (L ^ n * chamberFlowSide L n T (N + i) k)
      let q := Real.exp (-depthLogCharge L v (N + i))
      let es := Real.exp (-depthLogCharge L v (N + i - k))
      let μs := depthMass L x (N + i - k)
      let bm := 1 - (L : ℝ)⁻¹
      let cm := μs * bm ^ 2 / (bm + μs) ^ 2
      let κD := (16 * (Ns : ℝ) ^ 3 * (bm⁻¹ + μs⁻¹))⁻¹
      let r₁ := μs ^ 2 / 24 * min κD (cm / 28)
      let v₀ := depthLogCharge L v (N + i)
      ∀ hcut : 2 * ⌈2 * p0 * Real.logb L v₀⌉₊ ≤ k,
      let μN := depthMass L x (N + i) +
        (chamberTunedFlowPair L n T (N + i) v ε α κd ρ bE x p0 2).1
      let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
      let R := (lineFluctuationRowSup (Fin 3) L (L * L ^ n) bE).toReal
      let C := sSup (landauWeightedColumnSums L bE
        {m : ℕ+ | ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ (m : ℕ) = L * L ^ n * t})
      let J := ⌈2 * p0 * Real.logb L v₀⌉₊
      let ℓ := L ^ (2 * J)
      let G := towerLandauGood L bE k Ns J ℓ (by omega) R
      let S := towerBox (Fin 3) L (κ := κb) k Ns
        (fun t : Fin k ↦ depthLogCharge L v (N + i - (j - (t : ℕ))) ^ p0)
      let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb Ns k ↦ gaussianReal 0 1
      let ζ : (TowerBasisIndex (Fin 3) L κb Ns k → ℝ) → TowerFluct (Fin 3) L Ns k :=
        fun z a l ↦ towerFluctOfBasis (Fin 3) L bE k Ns z ⟨a, l⟩
      ∃ θ : Fin 3 → ℝ, (∀ a, |θ a - Real.pi| ≤ r₁) ∧
      ∃ A : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) → ℝ,
        LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 ∧ (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) ∧
        (∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ r₁) ∧
        let tw := fun a : Fin 3 ↦ θ a / (es * (Ns : ℝ))
        let B := fun z ↦ towerBlockedOperator L chamberGamma w ρ k Ns q
          (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
          (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
            (towerCurlScale L (Fin 3) k • tw) l.dir) (ζ z)
        let Dc := fun z ↦ towerCoarseOperator L chamberGamma w ρ k Ns q
          (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
          (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
            (towerCurlScale L (Fin 3) k • tw) l.dir) (ζ z)
        (∫ z in S, (Gᶜ).indicator (fun _ ↦ (1 : ℝ)) z *
            ((B z).det * (Dc z).det).re ∂ν) /
          (∫ z in S, (B z).det * (Dc z).det ∂ν).re ≤
          W * ((J : ℝ) * (towerSize L Ns k : ℝ) ^ 3 *
            Real.exp (-(2 * R / C * v₀ ^ (6 * p0)))) := by
  subst hp9
  obtain ⟨CP, γP, -, -, 𝒮, h𝒮, CT, -, γT, -, -, H7⟩ :=
    exists_constants_twistAverage_measure_step_seven_of_mem_terminalCeilingSet_wilson hρ hρ1
      hα0 hα1
  have hL13 : 13 ≤ L := le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1n : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hC0 : 1 ≤ terminalCalibConst CP γP 𝒮 1 :=
    one_le_terminalCalibConst CP γP (zero_le_one.trans h𝒮) one_pos
  filter_upwards [H7 L hL bE hbE hLfl κd hκd1 hκd2 ε hε hε1 hεα,
    eventually_exists_chamberTunedPair_stop_ae_isUnit_det hρ hρ1 L hL hLfl hα0 hα1 bE hbE κd
      hκd1 hκd2 ε hε hε1 hεα ((9 : ℕ) : ℝ) (by norm_num)] with n h7 hu
  obtain ⟨ē₁, hē₁, H7'⟩ := h7
  obtain ⟨ē₂, hē₂, HU⟩ := hu
  -- a ceiling of the terminal ceiling set at `C₀ = terminalCalibConst C_P γ_P 𝒮 1`
  obtain ⟨V₁, -, he'⟩ := exists_min_mem_terminalCeilingSet_of_one_le hε
    (show ε ≤ orderedEpsilon from hε1) (by omega : 2 ≤ L) (M := (L : ℝ) ^ n)
    (one_le_pow₀ hL1.le) hC0 orderedKZero 0 (gammaSigma := 1) one_pos (eBar0 := 1) one_pos
  refine ⟨min (min ē₁ ē₂) (min 1 (min (1 / 3) (Real.exp (-V₁)))),
    lt_min (lt_min hē₁ hē₂) he'.1, ?_⟩
  intro e he i hei x v T
  have hx0 : (0 : ℝ) < x := inv_pos.2 (pow_pos hL0 i)
  have hev : Real.exp (-v) = e * √((L : ℝ) ^ i) := by
    change Real.exp (-(-Real.log (e * √((L ^ i : ℕ) : ℝ)))) = _
    rw [neg_neg, Real.exp_log (mul_pos he (Real.sqrt_pos.2
      (Nat.cast_pos.2 (pow_pos (NeZero.pos L) i)))), Nat.cast_pow]
  have hvK : Real.exp (-v) ≤ min 1 (min (1 / 3) (Real.exp (-V₁))) :=
    hev.trans_le (hei.trans (min_le_right _ _))
  obtain ⟨-, h8K, hlogK, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  have hv0 : 0 < v := by linarith only [h8K]
  have h31 : (31 * L + 16 : ℝ) < v ^ 2 := by
    have h1' := (he'.2.2 v hlogK).2.2.1
    have h2' : v ≤ v ^ 2 := le_self_pow₀ (by linarith only [h8K]) two_ne_zero
    linarith only [h1', h2']
  have hT : depthSizeIndex L n 2 T v 0 ≤ 0 := by
    change depthSizeIndex L n 2 (n + depthSizeExp L 2 v 0) v 0 ≤ 0
    simp only [depthSizeIndex]
    omega
  -- the factor of Step 7 as a function of the stop data, and the radius `r_1`
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = stopDepth L n 2 T v := ⟨_, rfl⟩
  obtain ⟨rf, hrf⟩ : ∃ rf : ℝ → ℝ → ℝ, ∀ ℓ μ, rf ℓ μ = μ ^ 2 / 24 *
      min (16 * ℓ ^ 3 * ((1 - (L : ℝ)⁻¹)⁻¹ + μ⁻¹))⁻¹
        (μ * (1 - (L : ℝ)⁻¹) ^ 2 / (1 - (L : ℝ)⁻¹ + μ) ^ 2 / 28) := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ, ∀ c ℓ u μ r, Φ c ℓ u μ r =
      (1 + 1 / 2 * Real.exp (-u) ^ (1 / 4 - 9 * ε)) *
        Real.exp (2 * (2 * (twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μ)
          (enlargedDerivConst (responseScaleConst CT γT))
          (enlargedRadiusConst μ (responseScaleConst CT γT)) * ℓ ^ 2 *
          Real.exp (-(enlargedRadiusConst μ (responseScaleConst CT γT) * ℓ))))) /
        ((1 - 1 / 2 * Real.exp (-u) ^ (1 / 4 - 9 * ε)) *
          (1 - (18 * ℓ ^ 3 * Real.exp (-u ^ 9 / 2) +
            6 * ℓ ^ 3 * Real.exp (-(u ^ 19 - 1) ^ 2 / 2)))) *
        (2 * Real.pi / r) ^ 3 * ((gaussianReal 0 1).real {z | |z| ≤ r} ^ c)⁻¹ :=
    ⟨_, fun _ _ _ _ _ ↦ rfl⟩
  have hcc : ∀ (a b : ℕ) [NeZero a] [NeZero b], a = b →
      Fintype.card (LatticePlaquette (Fin 3 → ZMod a) (Fin 3)) =
        Fintype.card (LatticePlaquette (Fin 3 → ZMod b) (Fin 3)) := by
    intro a b _ _ h
    subst h
    rfl
  refine ⟨max (Φ (Fintype.card (LatticePlaquette (Fin 3 → ZMod (L ^ (T + s))) (Fin 3)))
    ((L ^ (T + s) : ℕ) : ℝ) (depthLogCharge L v s) (depthMass L x s)
    (rf ((L ^ (T + s) : ℕ) : ℝ) (depthMass L x s))) 0, le_max_right _ _, ?_⟩
  intro N hNi j hj k Ns q es μs bm cm κD r₁ v₀ hcut μN w R C J ℓ G S ν ζ
  -- the scales of the stop: `k_⋆ = K - s_⋆`, `ℓ_⋆ = L^{T + s_⋆} = L M K'`
  have hK : stopDepth L n 2 T v < N + i :=
    stopDepth_lt_of_three_le hL1n hv0 hscale (Or.inl rfl) hNi
  obtain ⟨hk1, -⟩ := stopLevel_eq hL1n hv0 hscale hT hK
  have hks : N + i - (j + 1) = s := by
    rw [hs]
    omega
  have hkK : j + 1 ≤ N + i := by omega
  have hside := unitSide_eq_chamberFlowSide hL13 hL hv0 hscale h31 hT (K := N + i) (j := j + 1)
    (le_of_eq (hs.symm.trans hks.symm))
  have hNeq : L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1)) = L ^ (T + s) := by
    rw [← mul_assoc, ← hside.1, hks]
  have hstop : Real.exp (-depthLogCharge L v (N + i - stopLevel L n 2 T (N + i) v)) ≤ ē₁ :=
    (Real.exp_le_exp.2 (neg_le_neg (le_depthLogCharge hL1n.le _))).trans
      (hev.trans_le (hei.trans ((min_le_left _ _).trans (min_le_left _ _))))
  -- the radius `r_1 ∈ (0, 1]`
  have hμK : 0 < depthMass L x (N + i) := depthMass_pos hL1n hx0 _
  have hμs0 : 0 < μs := depthMass_pos hL1n hx0 _
  have hμs1 : μs ≤ 1 := depthMass_le_one hL1n hx0 _
  obtain ⟨-, hcmμ, -⟩ := mul_sq_div_add_sq_le_sub_sq_div_inv_add_inv hbm0 le_rfl hμs0
  have hcm0 : 0 < cm := div_pos (mul_pos hμs0 (pow_pos hbm0 2)) (pow_pos (add_pos hbm0 hμs0) 2)
  have hNs0 : (0 : ℝ) < ((L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1)) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (NeZero.pos _)
  have hκD : 0 < κD := inv_pos.2 (mul_pos (mul_pos (by norm_num) (pow_pos hNs0 3))
    (add_pos (inv_pos.2 hbm0) (inv_pos.2 hμs0)))
  have hmin0 : 0 < min κD (cm / 28) := lt_min hκD (div_pos hcm0 (by norm_num))
  have hr0 : 0 < r₁ := mul_pos (div_pos (pow_pos hμs0 2) (by norm_num)) hmin0
  have hr1 : r₁ ≤ 1 := by
    have hμ2 : μs ^ 2 ≤ 1 := pow_le_one₀ hμs0.le hμs1
    have hcm1 : μs * (1 - (L : ℝ)⁻¹) ^ 2 / (1 - (L : ℝ)⁻¹ + μs) ^ 2 / 28 ≤ 1 := by
      linarith only [hcmμ, hμs1]
    calc r₁ = μs ^ 2 / 24 * min κD (cm / 28) := rfl
      _ ≤ 1 / 24 * 1 := mul_le_mul (by linarith only [hμ2])
          ((min_le_right _ _).trans hcm1) hmin0.le (by norm_num)
      _ ≤ 1 := by norm_num
  -- Step 7 at `𝓑 = 𝒢ᶜ`
  obtain ⟨νb, hνb, H7N⟩ := H7' (CF := 𝒮) (γF := 1) le_rfl one_pos (by norm_num) T (N + i) v x 1 0
    1 _ le_rfl zero_le_one he' hvK hT hK hx0 hstop j hj r₁ hr0 hr1
  have hGm : MeasurableSet Gᶜ :=
    (isClosed_towerLandauGood L bE k Ns J ℓ _ R).measurableSet.compl
  obtain ⟨θ, hθ, A, hdiv, hmean, hcurl, h7⟩ := H7N Gᶜ hGm
  have hθ' : ∀ a, |θ a - Real.pi| ≤ r₁ := fun a ↦ by
    have h := hθ a (Set.mem_univ a)
    rw [abs_le]
    exact ⟨by linarith only [h.1], by linarith only [h.2, hr0]⟩
  -- the law matching under the null singular set
  have hU := HU e he i (hei.trans ((min_le_left _ _).trans (min_le_right _ _))) N hNi j hj r₁
    hr0.le hr1 θ A hdiv hmean hcurl
  have hm := setIntegral_indicator_re_fineWeight_div_eq_det L bE ρ
    (Real.exp (-depthLogCharge L v (N + i)))
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L v (N + i))) (depthMass L x (N + i))
    (chamberTunedFlowPair L n T (N + i) v ε α κd ρ bE x ((9 : ℕ) : ℝ) 2).1 hL1n hρ.le hμK
    (chamberTunedFlowPair L n T (N + i) v ε α κd ρ bE x ((9 : ℕ) : ℝ) 2).2 j
    (L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1)))
    (fun t : Fin (j + 1) ↦ depthLogCharge L v (N + i - (j - (t : ℕ))) ^ ((9 : ℕ) : ℝ))
    (towerCurlScale L (Fin 3) (j + 1) • (A + fun l : LatticeLink (Fin 3 → ZMod
      (L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1)))) (Fin 3) ↦
        θ l.dir / (Real.exp (-depthLogCharge L v (N + i - (j + 1))) *
          ((L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1)) : ℕ) : ℝ)))) hU Gᶜ
  have h7' := hm.symm.trans_le h7
  -- Step 6 for the Step 7 measure
  have hNt : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧
      L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1)) = L * L ^ n * t :=
    ⟨chamberFlowSide L n T (N + i) (j + 1), hside.2.1, hside.2.2, (mul_assoc _ _ _).symm⟩
  have hM : 0 < ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
      depthMass L x (N + i) - ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := by
    change 0 < ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
      depthMass L x (N + i) - ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i
    linarith only [hμK]
  have hv₀ : 0 < depthLogCharge L v (N + i) := by
    linarith only [le_depthLogCharge (vK := v) hL1n.le (N + i), h8K]
  have h6 : νb.real {F | towerBasisCoord (Fin 3) L bE (j + 1)
        (L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1)))
        (fun c ↦ towerCoordOf (Fin 3) L (j + 1)
          (L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1))) F (.inr c)) ∈ Gᶜ} /
      νb.real Set.univ ≤ (J : ℝ) * (towerSize L Ns k : ℝ) ^ 3 *
        Real.exp (-(2 * R / C * v₀ ^ (6 * ((9 : ℕ) : ℝ)))) :=
    twistAverage_compl_towerLandauGood_le (M := L * L ^ n) hL (by omega) bE (j + 1)
      (L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1))) hNt
      (Real.exp_pos (-depthLogCharge L v (N + i))) hρ.le hρ1 hM
      (chamberTunedFlowPair L n T (N + i) v ε α κd ρ bE x ((9 : ℕ) : ℝ) 2).1
      (chamberTunedFlowPair L n T (N + i) v ε α κd ρ bE x ((9 : ℕ) : ℝ) 2).2 hv₀ hcut νb hνb
  -- the factor of Step 7 does not depend on the cutoff
  have e1 := hΦ (Fintype.card (LatticePlaquette (Fin 3 → ZMod
      (L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1)))) (Fin 3)))
    ((L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1)) : ℕ) : ℝ)
    (depthLogCharge L v (N + i - (j + 1))) ((L : ℝ) ^ (j + 1) * depthMass L x (N + i)) r₁
  have hr₁ : r₁ = rf ((L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1)) : ℕ) : ℝ)
      (depthMass L x (N + i - (j + 1))) :=
    (hrf ((L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1)) : ℕ) : ℝ)
      (depthMass L x (N + i - (j + 1)))).symm
  have hW := ((e1.symm.trans (congr (congr (congr (congr (congrArg Φ (hcc _ _ hNeq))
    (congrArg (Nat.cast : ℕ → ℝ) hNeq)) (congrArg (depthLogCharge L v) hks))
    ((pow_mul_depthMass_eq (NeZero.pos L) hkK x).trans (congrArg (depthMass L x) hks)))
    (hr₁.trans (congr (congrArg rf (congrArg (Nat.cast : ℕ → ℝ) hNeq))
      (congrArg (depthMass L x) hks))))).le).trans (le_max_left _ (0 : ℝ))
  -- the pair
  refine ⟨θ, hθ', A, hdiv, hmean, hcurl, ?_⟩
  intro tw B Dc
  have hF : towerCurlScale L (Fin 3) k •
      (A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦ tw l.dir) =
      towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
        (towerCurlScale L (Fin 3) k • tw) l.dir :=
    smul_add _ _ _
  dsimp only [B, Dc]
  rw [← hF]
  refine h7'.trans ((mul_le_mul_of_nonneg_right hW ?_).trans
    (mul_le_mul_of_nonneg_left h6 (le_max_right _ _)))
  exact div_nonneg measureReal_nonneg measureReal_nonneg

/-- WEAKER than the print, said first: `p_0 = 9` only (the exponent of the carrier's Step 7 and
of the tuned pair of the leaf); the class tops `m̄ = L^{-i}`, eventually in the block exponent
`n`, `r = 2`; Step 9 enters through
`eventually_exists_chamberTunedPair_stop_law_le_add_three_mul`, which departs from the print's
route (the reference of the remainder and of (K23) is `D_{k⋆}(𝒜')`, not `D_{k⋆}(c_θ)`,
l.5348, l.5352).
**The good pair of Steps 7 and 9 of Proposition 6.2 at the tuned pair, with the clause
`(3/4) ϖ μ̄(𝒢ᶜ) ≤ c_⋆/16`** (QED3_supplement.tex 4c4750b l.5269–5310, l.5343–5358, l.5367): the
premise `hgood` of `eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair`, in its form,
at `p_0 = 9`, with no premise. Eventually in `n`, below a ceiling `ē` and for large `N`, at the
stop level `k_⋆ = j + 1` with the cutoff clause, there are a pair `(θ, A)` of that statement's
set and real numbers `ϖμ`, `P₀` with `(3/4) ϖμ ≤ c_⋆/16`,
`𝖯^{A'}(𝒢ᶜ) ≤ e_⋆^{5/4-12ε} + 3 P₀` and `P₀ ≤ ϖμ`.
CONTENT OF THE STATEMENT (RV274, ruling 470 D1): `ϖμ` and `P₀` are existential and are tied
neither to the pair nor to a law; `∃ ϖμ P₀, (3/4) ϖμ ≤ c_⋆/16 ∧ a ≤ E + 3 P₀ ∧ P₀ ≤ ϖμ` holds
exactly when `a ≤ E + c_⋆/4`. The statement (token-equal to the binder) therefore says ONE
bound, `𝖯^{A'}(𝒢ᶜ) ≤ e_⋆^{5/4-12ε} + c_⋆/4` at some pair of the set (the denominator of
`𝖯^{A'}` is positive, `eventually_exists_chamberTunedPair_stop_setIntegral_norm_det_pos`); the
Step 7 conjunct and the clause carry no further content inside it. The tie
`ϖμ = W j_1 n³ e^{-(2 κ_1/κ_∞) v_0^{6 p_0}}` (an upper bound of the print's `ϖ μ̄(𝒢ᶜ)`),
`P₀ = 𝖯^{0,A'}(𝒢ᶜ)` (the quotient of `det B det 𝒟`) is made in this PROOF and is a statement
only of `eventually_exists_pair_chamberTunedPair_stop_compl_towerLandauGood_le`. Proof: the pair and
`P₀ ≤ ϖμ` from `eventually_exists_pair_chamberTunedPair_stop_compl_towerLandauGood_le`; Step 9
at that pair and `G = 𝒢` (closed, hence Borel) from
`eventually_exists_chamberTunedPair_stop_law_le_add_three_mul`; the clause from
`eventually_mul_cube_exceptional_bound_stopLevel_le` at `c = c_- / 12` and `c_- ≤ c_⋆`
(`mul_sq_div_add_sq_le_sub_sq_div_inv_add_inv`). -/
theorem eventually_exists_chamberTunedPair_goodPair {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α)
    (p0 : ℝ) (hp9 : p0 = ((9 : ℕ) : ℝ)) :
    ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * √((L : ℝ) ^ i) ≤ ē → ∀ᶠ N : ℕ in atTop,
      let x : ℝ := ((L : ℝ) ^ i)⁻¹
      let v : ℝ := -Real.log (e * √((L ^ i : ℕ) : ℝ))
      let T := n + depthSizeExp L 2 v 0
      ∀ j : ℕ, j + 1 = stopLevel L n 2 T (N + i) v →
      let k := j + 1
      let Ns := L * (L ^ n * chamberFlowSide L n T (N + i) k)
      let q := Real.exp (-depthLogCharge L v (N + i))
      let es := Real.exp (-depthLogCharge L v (N + i - k))
      let μs := depthMass L x (N + i - k)
      let b := blockPenaltyCoeff (L : ℝ) k
      let d := (b⁻¹ + μs⁻¹)⁻¹
      let cs := d - d ^ 2 / b
      let bm := 1 - (L : ℝ)⁻¹
      let cm := μs * bm ^ 2 / (bm + μs) ^ 2
      let κD := (16 * (Ns : ℝ) ^ 3 * (bm⁻¹ + μs⁻¹))⁻¹
      let r₁ := μs ^ 2 / 24 * min κD (cm / 28)
      let v₀ := depthLogCharge L v (N + i)
      ∀ hcut : 2 * ⌈2 * p0 * Real.logb L v₀⌉₊ ≤ k,
      let μN := depthMass L x (N + i) +
        (chamberTunedFlowPair L n T (N + i) v ε α κd ρ bE x p0 2).1
      let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
      let R := (lineFluctuationRowSup (Fin 3) L (L * L ^ n) bE).toReal
      let J := ⌈2 * p0 * Real.logb L v₀⌉₊
      let ℓ := L ^ (2 * J)
      let G := towerLandauGood L bE k Ns J ℓ (by omega) R
      let S := towerBox (Fin 3) L (κ := κb) k Ns
        (fun t : Fin k ↦ depthLogCharge L v (N + i - (j - (t : ℕ))) ^ p0)
      let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb Ns k ↦ gaussianReal 0 1
      let ζ : (TowerBasisIndex (Fin 3) L κb Ns k → ℝ) → TowerFluct (Fin 3) L Ns k :=
        fun z a l ↦ towerFluctOfBasis (Fin 3) L bE k Ns z ⟨a, l⟩
      ∃ θ : Fin 3 → ℝ, (∀ a, |θ a - Real.pi| ≤ r₁) ∧
      ∃ A : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) → ℝ,
        LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 ∧ (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) ∧
        (∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ r₁) ∧
      ∃ ϖμ P₀ : ℝ,
        let tw := fun a : Fin 3 ↦ θ a / (es * (Ns : ℝ))
        let B := fun z ↦ towerBlockedOperator L chamberGamma w ρ k Ns q
          (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
          (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
            (towerCurlScale L (Fin 3) k • tw) l.dir) (ζ z)
        3 / 4 * ϖμ ≤ cs / 16 ∧
          (∫ z in S \ G, ‖(B z).det‖ ∂ν) / (∫ z in S, ‖(B z).det‖ ∂ν) ≤
            es ^ (5 / 4 - 12 * ε) + 3 * P₀ ∧ P₀ ≤ ϖμ := by
  have hp0 : 1 ≤ p0 := by
    rw [hp9]
    norm_num
  have hL13 : 13 ≤ L := le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1n : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  filter_upwards [eventually_exists_pair_chamberTunedPair_stop_compl_towerLandauGood_le hρ hρ1 L
      hL hLfl hα0 hα1 bE hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp9,
    eventually_exists_chamberTunedPair_stop_law_le_add_three_mul hρ hρ1 L hL hLfl hα0 hα1 bE hbE
      κd hκd1 hκd2 ε hε hε1 hεα p0 hp0] with n h2 h9
  obtain ⟨ē₂, hē₂, H2⟩ := h2
  obtain ⟨ē₉, hē₉, H9⟩ := h9
  -- a ceiling of the terminal ceiling set, for the scales of the stop
  obtain ⟨V₁, -, he'⟩ := exists_min_mem_terminalCeilingSet_of_one_le hε
    (show ε ≤ orderedEpsilon from hε1) (by omega : 2 ≤ L) (M := (L : ℝ) ^ n)
    (one_le_pow₀ hL1.le) (le_refl (1 : ℝ)) orderedKZero 0 (gammaSigma := 1) one_pos
    (eBar0 := 1) one_pos
  -- the constants `κ_1 > 0` and `κ_∞ > 0`
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = sSup (landauWeightedColumnSums L bE
      {m : ℕ+ | ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ (m : ℕ) = L * L ^ n * t}) := ⟨_, rfl⟩
  have hRC : 0 < 2 * (lineFluctuationRowSup (Fin 3) L (L * L ^ n) bE).toReal / Cc := by
    let sides := {m : ℕ+ | ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ (m : ℕ) = L * L ^ n * t}
    let N₀ : ℕ+ := ⟨L * L ^ n * 13, Nat.mul_pos (NeZero.pos _) (by norm_num)⟩
    have hS : N₀ ∈ sides := ⟨13, by decide, le_rfl, rfl⟩
    have hN2 : 2 ≤ (N₀ : ℕ) :=
      (by norm_num : 2 ≤ 13).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (L * L ^ n)))
    obtain ⟨-, -, hR, hC⟩ := isLUB_landauSchurSums_pos L hL (by omega) bE hS hN2
    have eR : sSup (landauRowSums L bE sides) =
        (lineFluctuationRowSup (Fin 3) L (L * L ^ n) bE).toReal :=
      (lineFluctuationRowSup_toReal_eq_sSup hL (by omega) (L * L ^ n) bE).symm
    have hR' : 0 < (lineFluctuationRowSup (Fin 3) L (L * L ^ n) bE).toReal := by
      rw [← eR]
      exact hR
    rw [hCc]
    exact div_pos (mul_pos two_pos hR') hC
  refine ⟨min (min ē₂ ē₉) (min 1 (min (1 / 3) (Real.exp (-V₁)))),
    lt_min (lt_min hē₂ hē₉) he'.1, ?_⟩
  intro e he i hei
  obtain ⟨W, -, H2e⟩ := H2 e he i (hei.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hx0 : (0 : ℝ) < ((L : ℝ) ^ i)⁻¹ := inv_pos.2 (pow_pos hL0 i)
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = -Real.log (e * √((L ^ i : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hev : Real.exp (-v) = e * √((L : ℝ) ^ i) := by
    rw [hv, neg_neg, Real.exp_log (mul_pos he (Real.sqrt_pos.2
      (Nat.cast_pos.2 (pow_pos (NeZero.pos L) i)))), Nat.cast_pow]
  obtain ⟨-, h8K, hlogK, hscale⟩ := scale_of_mem_terminalCeilingSet he'
    (hev.trans_le (hei.trans (min_le_right _ _)))
  have hv0 : 0 < v := by linarith only [h8K]
  have h31 : (31 * L + 16 : ℝ) < v ^ 2 := by
    have h1' := (he'.2.2 v hlogK).2.2.1
    have h2' : v ≤ v ^ 2 := le_self_pow₀ (by linarith only [h8K]) two_ne_zero
    linarith only [h1', h2']
  -- the clause `(3/4) ϖμ ≤ c_-/16` for large `N`
  obtain ⟨cf, hcf⟩ : ∃ cf : ℕ → ℝ, ∀ t, cf t = depthMass L ((L : ℝ) ^ i)⁻¹ t *
      (1 - (L : ℝ)⁻¹) ^ 2 / (1 - (L : ℝ)⁻¹ + depthMass L ((L : ℝ) ^ i)⁻¹ t) ^ 2 / 12 :=
    ⟨_, fun _ ↦ rfl⟩
  have hc : 0 < cf (stopDepth L n 2 (n + depthSizeExp L 2 v 0) v) := by
    have hμ0 : 0 < depthMass L ((L : ℝ) ^ i)⁻¹
        (stopDepth L n 2 (n + depthSizeExp L 2 v 0) v) := depthMass_pos hL1n hx0 _
    rw [hcf]
    exact div_pos (div_pos (mul_pos hμ0 (pow_pos hbm0 2)) (pow_pos (add_pos hbm0 hμ0) 2))
      (by norm_num)
  have hcl := eventually_mul_cube_exceptional_bound_stopLevel_le hL1n hv0 hscale n i hp0
    (L ^ (n + depthSizeExp L 2 v 0 + stopDepth L n 2 (n + depthSizeExp L 2 v 0) v)) W hRC hc
  subst hv hCc
  filter_upwards [hcl, eventually_ge_atTop 3] with N hclN hN3
  intro x v T j hj k Ns q es μs b d cs bm cm κD r₁ v₀ hcut μN w R J ℓ G S ν ζ
  -- the scales of the stop: `k_⋆ = K - s_⋆`, `ℓ_⋆ = L^{T + s_⋆}`
  have hT : depthSizeIndex L n 2 T v 0 ≤ 0 := by
    change depthSizeIndex L n 2 (n + depthSizeExp L 2 v 0) v 0 ≤ 0
    simp only [depthSizeIndex]
    omega
  have hK : stopDepth L n 2 T v < N + i :=
    stopDepth_lt_of_three_le hL1n hv0 hscale (Or.inl rfl) (by omega)
  have hk1 : stopLevel L n 2 T (N + i) v = N + i - stopDepth L n 2 T v :=
    (stopLevel_eq hL1n hv0 hscale hT hK).1
  have hks : N + i - k = stopDepth L n 2 T v := by
    change N + i - (j + 1) = _
    rw [hj, hk1]
    omega
  have hk1' : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le j)
  have hside := unitSide_eq_chamberFlowSide hL13 hL hv0 hscale h31 hT (j := k) hks.ge
  have hNeq : Ns = L ^ (T + stopDepth L n 2 T v) := by
    change L * (L ^ n * chamberFlowSide L n T (N + i) k) = _
    rw [← mul_assoc, ← hside.1, hks]
  -- the radius `r_1 ∈ [0, 1]` and `c_- ≤ c_⋆`
  have hμs0 : 0 < μs := depthMass_pos hL1n hx0 _
  have hμs1 : μs ≤ 1 := depthMass_le_one hL1n hx0 _
  have hb0 : 1 - (L : ℝ)⁻¹ ≤ b := sub_le_blockPenaltyCoeff hL1 hk1'
  obtain ⟨hcm0, hcmμ, hcmcs⟩ := mul_sq_div_add_sq_le_sub_sq_div_inv_add_inv hbm0 hb0 hμs0
  have hg : 0 < (1 - (L : ℝ)⁻¹)⁻¹ + μs⁻¹ := add_pos (inv_pos.2 hbm0) (inv_pos.2 hμs0)
  have hNs0 : (0 : ℝ) < ((L * (L ^ n * chamberFlowSide L n T (N + i) (j + 1)) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (NeZero.pos _)
  have hκD : 0 < κD := inv_pos.2 (mul_pos (mul_pos (by norm_num) (pow_pos hNs0 3)) hg)
  have hmin0 : 0 ≤ min κD (cm / 28) := le_min hκD.le (div_nonneg hcm0 (by norm_num))
  have hr0 : 0 ≤ r₁ := mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) hmin0
  have hr1 : r₁ ≤ 1 := by
    have hμ2 : μs ^ 2 ≤ 1 := pow_le_one₀ hμs0.le hμs1
    have hcm1 : μs * (1 - (L : ℝ)⁻¹) ^ 2 / (1 - (L : ℝ)⁻¹ + μs) ^ 2 / 28 ≤ 1 := by
      linarith only [hcmμ, hμs1]
    calc r₁ = μs ^ 2 / 24 * min κD (cm / 28) := rfl
      _ ≤ 1 / 24 * 1 := mul_le_mul (by linarith only [hμ2])
          ((min_le_right _ _).trans hcm1) hmin0 (by norm_num)
      _ ≤ 1 := by norm_num
  -- the pair of Steps 6 and 7, and Step 9 at it
  obtain ⟨θ, hθ, A, hdiv, hmean, hcurl, h7⟩ := H2e N (by omega) j hj hcut
  have hG : MeasurableSet G := (isClosed_towerLandauGood L bE k Ns J ℓ _ R).measurableSet
  have h9 := H9 e he i (hei.trans ((min_le_left _ _).trans (min_le_right _ _))) N (by omega) j hj
    r₁ hr0 hr1 θ A hdiv hmean hcurl G hG
  -- the clause `(3/4) ϖμ ≤ c_-/16 ≤ c_⋆/16`
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = W * ((J : ℝ) * (towerSize L Ns k : ℝ) ^ 3 *
      Real.exp (-(2 * R / sSup (landauWeightedColumnSums L bE
        {m : ℕ+ | ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ (m : ℕ) = L * L ^ n * t}) * v₀ ^ (6 * p0)))) :=
    ⟨_, rfl⟩
  have hts : (towerSize L Ns k : ℝ) =
      (towerSize L (L ^ (T + stopDepth L n 2 T v)) (j + 1) : ℝ) :=
    congrArg (fun m : ℕ ↦ (towerSize L m (j + 1) : ℝ)) hNeq
  have hb : X ≤ cm / 12 := by
    rw [hX, hts]
    exact (hclN j hj).trans_eq ((congrArg cf hks.symm).trans (hcf _))
  have hcc : cm ≤ cs := hcmcs
  have h34 : 3 / 4 * X ≤ cs / 16 := by linarith only [hb, hcc]
  subst hX
  exact ⟨θ, hθ, A, hdiv, hmean, hcurl, _, _, h34, h9, h7⟩

/-- WEAKER than the print, said first: the class tops `m̄ = L^{-i}` only, eventually in the
block exponent `n`, `r = 2`, `p_0 = 9` (Proposition 6.2 (a), l.4911–4912, states the anchor at
every `m̄ ∈ (0, 1]` with `e h(m̄)^{1/2} ≤ e₁`); Step 9 by the route of
`eventually_exists_chamberTunedPair_stop_law_le_add_three_mul`, which departs from the print's;
THE PAIR is `chamberTunedPair`, the fixed-point pair of the truncated maps `chamberFlowStep`; it
is the print's `P_N(e)` by `eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint` in that
theorem's frame (eventually in the block exponent, `e √h` below its ceiling, `N + log_L h ≥ 3`),
which this statement does not use; that its range, with the least of the two ceilings and
`N_A(e, i) ≥ 3`, lies in that frame is
`eventually_exists_neg_mul_sq_le_chamberTunedPair_fixedPoint`. The inequality also holds for
`m₀ = 0`.
**The anchor of Proposition 6.2 (a) at the tuned pair, with no premise** (QED3_supplement.tex
4c4750b l.4911–4912, proof l.5130–5377): the premise `hanchor` of
`eventually_exists_chamberTunedPair_half_le_of_anchor_junction`, in its form, at `p_0 = 9`:
eventually in `n`, one ceiling `ē`, one `C_W ≥ 0` and thresholds `N_A(e, i)` with
`φ_N(L^{-i}) ≥ -C_W e²` for `e L^{i/2} ≤ ē` and `N ≥ N_A(e, i)`. It is
`eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair` at the good pair
`eventually_exists_chamberTunedPair_goodPair`. -/
theorem eventually_exists_neg_mul_sq_le_chamberTunedPair {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α) :
    ∀ᶠ n in atTop, ∃ (ē CW : ℝ) (NA : ℝ → ℕ → ℕ), 0 < ē ∧ 0 ≤ CW ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē → ∀ N : ℕ, NA e i ≤ N →
        -(CW * e ^ 2) ≤ ((L : ℝ) ^ i)⁻¹ + (L : ℝ) ^ N *
          (chamberTunedPair ρ L n 2 ε α κd bE ((L : ℝ) ^ i)⁻¹ ((9 : ℕ) : ℝ) N e).1 :=
  eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair hρ hρ1 L hL hLfl hα0 hα1 bE hbE κd
    hκd1 hκd2 ε hε hε1 hεα ((9 : ℕ) : ℝ) (by norm_num)
    (eventually_exists_chamberTunedPair_goodPair hρ hρ1 L hL hLfl hα0 hα1 bE hbE κd hκd1 hκd2 ε
      hε hε1 hεα ((9 : ℕ) : ℝ) rfl)

/-- WEAKER than the print, said first: only the lower half of l.4886, in the frame of
`eventually_exists_chamberTunedPair_half_le_of_anchor_junction` (the constant-free form,
eventually in the block exponent `n`), at the constants `ε = orderedEpsilon`, `α = 399/400`,
`κ_d = 7κ₀ + 7`, `p₀ = 9`, `r = 2` of `eventually_exists_chargeCeiling_chamberTunedPair_junction`;
Step 9 by the route of `eventually_exists_chamberTunedPair_stop_law_le_add_three_mul`, which
departs from the print's; THE PAIR is `chamberTunedPair`, the fixed-point pair of the truncated
maps `chamberFlowStep`; it is the print's `P_N(e)` by
`eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint` in that theorem's frame (`e √h`
below a ceiling, `N + log_L h ≥ 3`), which this statement does not use; that its range
`e ≤ (m̄/(4C))^{1/2}`, `N ≥ N₁(e)`, with `C` and `N₁` enlarged, lies in that frame is
`eventually_exists_chamberTunedPair_half_le_fixedPoint`. The inequality also holds for `m₀ = 0`.
**The lower half of QCM1 Theorem 6.1 (a) at the native tuned pair, with no premise**
(QED3_supplement.tex 4c4750b l.4879–4886, proof l.5379–5413): eventually in `n`, one `C > 0` and
one `N₁(e)` with `½ m̄ L^{-N} ≤ m̄ L^{-N} + m_{0,N}(e)` for `0 < m̄ ≤ 1`,
`0 < e ≤ (m̄/(4C))^{1/2}` and `N ≥ N₁(e)`, where `m_{0,N}(e)` is the first component of
`chamberTunedPair`. It is `eventually_exists_chamberTunedPair_half_le_of_goodPair_junction` at the
good pair `eventually_exists_chamberTunedPair_goodPair` and at (J) of Proposition 6.3 (d),
`eventually_exists_chargeCeiling_chamberTunedPair_junction`. -/
theorem eventually_exists_chamberTunedPair_half_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ)
    [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ᶠ n in atTop, ∃ (C : ℝ) (N₁ : ℝ → ℕ), 0 < C ∧
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e → e ≤ √(mbar / (4 * C)) →
      ∀ N, N₁ e ≤ N →
        mbar * (L : ℝ) ^ (-(N : ℤ)) / 2 ≤ mbar * (L : ℝ) ^ (-(N : ℤ)) +
          (chamberTunedPair ρ L n 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar
            ((9 : ℕ) : ℝ) N e).1 := by
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  have hεα : 1 - orderedEpsilon < 399 / 400 := by norm_num [orderedEpsilon]
  have hα0 : (0 : ℝ) ≤ 399 / 400 := by norm_num
  have hα1 : (399 / 400 : ℝ) < 1 := by norm_num
  have hL8r : (8 : ℝ) ≤ L := by
    exact_mod_cast le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hκd : (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hL8r)
      (by linarith only [Polymer.decay₀_nonneg] : (0 : ℝ) ≤ decay₀ + 3), Polymer.decay₀_nonneg]
  exact eventually_exists_chamberTunedPair_half_le_of_goodPair_junction hρ hρ1 L hL hLfl hα0 hα1
    bE hbE (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα ((9 : ℕ) : ℝ) (by norm_num)
    (eventually_exists_chamberTunedPair_goodPair hρ hρ1 L hL hLfl hα0 hα1 bE hbE
      (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα ((9 : ℕ) : ℝ) rfl)
    (eventually_exists_chargeCeiling_chamberTunedPair_junction hρ hρ1 L hL hLfl bE hbE)

/-- WEAKER than the print, said first: what `eventually_exists_chamberTunedPair_half_le` and
`eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint` say first (the lower half of
l.4886 only, in its constant-free form, eventually in the block exponent `m`, at
`ε = orderedEpsilon`, `α = 399/400`, `κ_d = 7κ₀ + 7`, `p₀ = 9`, `r = 2`; Step 9 by the route of
`eventually_exists_chamberTunedPair_stop_law_le_add_three_mul`; the existential charge ceiling
`ē` of the identification, `1 - ε < α`, the `‖·‖^x` size clause not restated, the readings of the
labels RV115-b and RV133-u); `C` and `N₁(e)` are those of the lower half enlarged to
`C ≥ 1/(4ē²)` and `N₁(e) ≥ 3`, not printed numbers. The clauses of the identification are its
statement text after its frame, copied verbatim, with its constants bound by `let`.
**The lower half of QCM1 Theorem 6.1 (a) at the print's `P_N(e)`: on the whole range of the
bound the bounded pair is the pair of the unique fixed point of eq:rgfl-fixed-point-map**
(QED3_supplement.tex 4c4750b l.4879–4886; QED3.tex 31a47c5 `P_N(e)` l.13738–13747, the
construction l.13669–13701): eventually in `m`, one `C > 0` and one `N₁(e)` such that for
`0 < m̄ ≤ 1`, `0 < e ≤ (m̄/(4C))^{1/2}` and `N ≥ N₁(e)`: (1)
`½ m̄ L^{-N} ≤ m̄ L^{-N} + m_{0,N}(e)`, `m_{0,N}(e)` the first component of `chamberTunedPair`;
(2) at `v_K = -log(e √h)`, `T = m + i_0`, `K = N + log_L h`, every clause of
`eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint` at the same constants:
`K ≤ k_* + 1`; (b) on the unit ball below the stop the step maps are the one-connection outputs;
(a) the two window lines; (i)–(v): the pair of (1) is the initial mass and the backward vacuum
at `j = 0` of the tuned trajectory, the only trajectory in `𝓑` with `m_t = 0`, `E_0 = 0` and the
two recursions. The range lies in the frame of the identification: `h = L^{⌊log_L m̄⁻¹⌋} ≤ m̄⁻¹`,
so `e √h ≤ e m̄^{-1/2} ≤ (4C)^{-1/2} ≤ ē` (`mul_sqrt_pow_toNat_log_inv_le_of_le_sqrt`), and
`N + log_L h ≥ N ≥ 3`. Proof: the lower half and the identification at one block exponent, with
`C ↦ max C (1/(4ē²))` and `N₁ ↦ max N₁ 3`. -/
theorem eventually_exists_chamberTunedPair_half_le_fixedPoint {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ᶠ m in atTop, ∃ (C : ℝ) (N₁ : ℝ → ℕ), 0 < C ∧
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e → e ≤ √(mbar / (4 * C)) →
      ∀ N, N₁ e ≤ N →
        mbar * (L : ℝ) ^ (-(N : ℤ)) / 2 ≤ mbar * (L : ℝ) ^ (-(N : ℤ)) +
          (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar
            ((9 : ℕ) : ℝ) N e).1 ∧
      ∀ (vK : ℝ) (T K : ℕ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      T = m + depthSizeExp L 2 vK 0 → K = N + (Int.log L mbar⁻¹).toNat →
    let r : ℕ := 2
    let ε : ℝ := orderedEpsilon
    let α : ℝ := 399 / 400
    let κd : ℝ := 7 * decay₀ + 7
    let p0 : ℝ := ((9 : ℕ) : ℝ)
    let t := stopLevel L m r T K vK
    let mj := tunedFlowMass t L (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε))
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    let Ej := tunedFlowActivity t L
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε))
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    K ≤ stopLevel L m r T K vK + 1 ∧
    (1 ≤ stopLevel L m r T K vK ∧ stopLevel L m r T K vK ≤ K ∧
      (∀ i < stopLevel L m r T K vK, 1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧
        m + 2 ≤ T + (K - (i + 1))) ∧
      (∀ j, j + 1 < stopLevel L m r T K vK →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (j + 1 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    haveI hd : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦
        S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
        ∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd (j + 1)),
          |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
          ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (j + 1))
              (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3))
              (chamberSingleStepActivity ρ L α bE (L ^ m) (j + 1) (chamberFlowSide L m T K (j + 1))
                (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) μ E.1.1) ∧
            chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 (j + 1) μ E =
      chamberRealSingleActivitySpace.castSide (pow_succ' L (j + 1)).symm
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
          rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F) ∧
      (∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (0 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
        ∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd 0),
          |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0)
              (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 3))
              (fun Y A ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                  (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                      L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                    (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                  (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                  (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                    (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                      (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                      (Real.exp (-depthLogCharge L vK K))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y (A, 0) +
                levelZeroSingleScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                  (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                    (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                  (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                  (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                  (Real.exp (-depthLogCharge L vK K)) α
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                  (depthLogCharge L vK K ^ p0)
                  (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                    activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                      (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) Y A) ∧
            chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 0 μ E =
      chamberRealSingleActivitySpace.castSide (by ring)
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K = K - (0 + 1) + 1 := by omega
          rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
            ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F)) ∧
      ((∀ j < stopLevel L m r T K vK, ∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd j),
        |μ| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) →
        ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
        ‖chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j μ E‖ ≤
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) *
            (‖E‖ / Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) / 16 +
              2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε)) ∧
      ∀ j < stopLevel L m r T K vK, ∀ (μ μ' : ℝ) (E E' : chamberFlowSpace L m T K vK ε α κd j),
        |μ| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) →
        |μ'| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) →
        ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
        ‖E'‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
        ‖chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j μ E -
            chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j μ' E'‖ ≤
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) *
            (‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) / 16 +
              Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε *
                (|μ - μ'| / Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) +
                  ‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε)))) ∧
      chamberTunedPair ρ L m r ε α κd bE mbar p0 N e =
        (mj 0, -∑ i ∈ Finset.range t, (((L : ℝ) ^ 3)⁻¹) ^ i *
          (chamberFlowVacuum L m T K vK ε α κd i (Ej i) +
            sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K i)
              (depthLogCharge L vK (K - i) ^ p0))) ∧
      mj t = 0 ∧ Ej 0 = 0 ∧
      (∀ j ≤ t, |mj j| ≤ 1 / 8 * Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) ∧
        ‖Ej j‖ ≤ 4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ∧
        ‖Ej j‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε)) ∧
      (∀ j < t, mj j = (L : ℝ)⁻¹ * mj (j + 1) - chamberFlowMass L m T K vK ε α κd j (Ej j) ∧
        Ej (j + 1) = chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j (mj j) (Ej j)) ∧
      ∀ (m' : ℕ → ℝ) (E' : ∀ j, chamberFlowSpace L m T K vK ε α κd j),
        (∀ j ≤ t, |m' j| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε)) →
        (∀ j ≤ t, ‖E' j‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε)) →
        m' t = 0 → E' 0 = 0 →
        (∀ j < t, m' j = (L : ℝ)⁻¹ * m' (j + 1) - chamberFlowMass L m T K vK ε α κd j (E' j) ∧
          E' (j + 1) = chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j (m' j) (E' j)) →
        ∀ j ≤ t, m' j = mj j ∧ E' j = Ej j := by
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  have hεα : 1 - orderedEpsilon < 399 / 400 := by norm_num [orderedEpsilon]
  have hα0 : (0 : ℝ) ≤ 399 / 400 := by norm_num
  have hα1 : (399 / 400 : ℝ) < 1 := by norm_num
  have hL1 : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL8r : (8 : ℝ) ≤ L := by
    exact_mod_cast le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hκd : (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hL8r)
      (by linarith only [Polymer.decay₀_nonneg] : (0 : ℝ) ≤ decay₀ + 3), Polymer.decay₀_nonneg]
  refine ((eventually_exists_chamberTunedPair_half_le hρ hρ1 L hL hLfl bE hbE).and
    (eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint hρ hρ1.le L hL hLfl hα0 hα1 bE
      hbE (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα ((9 : ℕ) : ℝ) 2
      le_rfl)).mono fun m hm ↦ ?_
  refine hm.1.elim fun C hC ↦ hC.elim fun N₁ hN₁ ↦ hm.2.elim fun ē hē ↦ ?_
  have hē0 : ē ≠ 0 := hē.1.ne'
  have hē2 : 0 < ē ^ 2 := pow_pos hē.1 2
  have hCC : C ≤ max C (1 / (4 * ē ^ 2)) := le_max_left _ _
  have hC4 : 1 ≤ 4 * max C (1 / (4 * ē ^ 2)) * ē ^ 2 := by
    have h4 : 4 * (1 / (4 * ē ^ 2)) * ē ^ 2 = 1 := by field_simp
    calc (1 : ℝ) = 4 * (1 / (4 * ē ^ 2)) * ē ^ 2 := h4.symm
      _ ≤ 4 * max C (1 / (4 * ē ^ 2)) * ē ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hē2.le
  refine ⟨max C (1 / (4 * ē ^ 2)), fun e ↦ max (N₁ e) 3, hN₁.1.trans_le hCC,
    fun mbar hm0 hm1 e he he7 N hN ↦ ⟨hN₁.2 mbar hm0 hm1 e he (he7.trans ?_) N
      ((le_max_left _ _).trans hN), ?_⟩⟩
  · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hm0.le (mul_pos (by norm_num) hN₁.1)
      (mul_le_mul_of_nonneg_left hCC (by norm_num)))
  · have hceil : e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē := by
      rw [Nat.cast_pow]
      exact mul_sqrt_pow_toNat_log_inv_le_of_le_sqrt hL1 hm0 hm1 he.le hē.1.le hC4 he7
    exact hē.2 mbar hm0 N e he hceil
      (((le_max_right _ _).trans hN).trans (Nat.le_add_right _ _))

/-- NOT shown, said first: a value of the first component different from zero; the basis and the
order families are obtained by choice (`exists_isReflectionEigenbasis`, a well-order of every
type); the block exponent `m`, the constant `C` and the cutoff function `N₁` are those the joined
statement chooses (they are existential), and the choice `m̄ = 1` is not the print's.

**JOINT WITNESS of the joined lower half at the regime of the tuned construction** (`ρ = 1/2`,
`ε = orderedEpsilon`, `α = 399/400`, `κ_d = 7 κ₀ + 7`, `p₀ = 9`, `r = 2`): there are
`L = 3^800` (odd, with the flow parameter condition,
`flowParameter_le_at_three_pow_eight_hundred`), a reflection eigenbasis, the four order families
(well orders), a block exponent `m` beyond the threshold, the charge `e = (m̄/(4C))^{1/2} > 0` at
the edge of the range and the cutoff `N = max(N₁(e), 3)` such that, at `m̄ = 1` (so `h = 1`),
`v_K = -log(e √h)`, `T = m + i_0`, `K = N + log_L h`, ALL hypotheses of
`eventually_exists_chamberTunedPair_half_le_fixedPoint` hold together (`0 < ρ < 1`, the frame,
`0 < m̄ ≤ 1`, `0 < e ≤ (m̄/(4C))^{1/2}`, `N ≥ N₁(e)`), and three of its conclusions are displayed:
the lower half, `k_* ≥ 2` (so the levels `0` and `1` are below the stop: the clauses over the
levels below the stop, at level zero and at a level `k ≥ 1`, are not vacuous) and the first
component of the bounded pair is the initial tuned mass.
REGIME-DEPENDENT hypotheses: the flow parameter condition (large `L`: witnessed at `3^800`; the
window of `κ_d` follows from `L ≥ 8` inside the proof of the joined statement), `ρ < 1`
(`ρ = 1/2`), the range of the charge (the charge at its edge) and `N ≥ N₁(e)` (with `N ≥ 3`). -/
example : ∃ (L : ℕ) (_ : NeZero L)
    (bE : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L))) ℝ
      (blockAxialKernel (Fin 3) L))
    (_ : ∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2)))
    (_ : ∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c)))
    (_ : ∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2)))
    (_ : ∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))),
    L = 3 ^ 800 ∧ Odd L ∧
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
    IsReflectionEigenbasis bE ∧
    ∃ (m : ℕ) (e vK : ℝ) (N T K : ℕ), 0 < e ∧ 3 ≤ N ∧
      vK = -Real.log (e * √(L ^ (Int.log L (1 : ℝ)⁻¹).toNat : ℕ)) ∧
      T = m + depthSizeExp L 2 vK 0 ∧ K = N + (Int.log L (1 : ℝ)⁻¹).toNat ∧
      1 * (L : ℝ) ^ (-(N : ℤ)) / 2 ≤ 1 * (L : ℝ) ^ (-(N : ℤ)) +
        (chamberTunedPair (1 / 2) L m 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE 1
          ((9 : ℕ) : ℝ) N e).1 ∧
      2 ≤ stopLevel L m 2 T K vK ∧
      (chamberTunedPair (1 / 2) L m 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE 1
          ((9 : ℕ) : ℝ) N e).1 =
        tunedFlowMass (stopLevel L m 2 T K vK) L
          (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * orderedEpsilon))
          (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * orderedEpsilon))
          (chamberFlowMass L m T K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7))
          (chamberFlowStep (1 / 2) L m T K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE 1
            ((9 : ℕ) : ℝ)) 0 := by
  obtain ⟨L, hL800⟩ : ∃ L : ℕ, L = 3 ^ 800 := ⟨_, rfl⟩
  have hLo : Odd L := by
    rw [hL800]
    exact Odd.pow (⟨1, rfl⟩ : Odd (3 : ℕ))
  have : NeZero L := ⟨hLo.pos.ne'⟩
  have hfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 := by
    rw [hL800]
    exact flowParameter_le_at_three_pow_eight_hundred
  obtain ⟨bE, hbE⟩ := exists_isReflectionEigenbasis (ι := Fin 3) hLo
  let i1 : ∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2)) :=
    fun _ _ ↦ IsWellOrder.linearOrder WellOrderingRel
  let i2 : ∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c)) :=
    fun _ _ _ ↦ IsWellOrder.linearOrder WellOrderingRel
  let i3 : ∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2)) :=
    fun _ ↦ IsWellOrder.linearOrder WellOrderingRel
  let i4 : ∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2)) :=
    fun _ ↦ IsWellOrder.linearOrder WellOrderingRel
  refine (eventually_exists_chamberTunedPair_half_le_fixedPoint (ρ := 1 / 2) (by norm_num)
    (by norm_num) L hLo hfl bE hbE).exists.elim fun m hm ↦
    hm.elim fun C hC ↦ hC.elim fun N₁ hN₁ ↦ ?_
  have he : 0 < √(1 / (4 * C)) :=
    Real.sqrt_pos.2 (div_pos one_pos (mul_pos (by norm_num) hN₁.1))
  have h := hN₁.2 1 one_pos le_rfl _ he le_rfl (max (N₁ (√(1 / (4 * C)))) 3) (le_max_left _ _)
  have h2 := h.2 _ _ _ rfl rfl rfl
  have hK := h2.1
  have h3 : 3 ≤ max (N₁ (√(1 / (4 * C)))) 3 := le_max_right _ _
  exact ⟨L, inferInstance, bE, i1, i2, i3, i4, hL800, hLo, hfl, hbE, m, √(1 / (4 * C)), _,
    max (N₁ (√(1 / (4 * C)))) 3, _, _, he, h3, rfl, rfl, rfl, h.1, by omega,
    congrArg Prod.fst h2.2.2.2.1⟩

/-- WEAKER than the print, said first: what `eventually_exists_neg_mul_sq_le_chamberTunedPair`
and `eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint` say first (the class tops
`m̄ = L^{-i}` only, eventually in the block exponent `m`, `r = 2`, `p_0 = 9`; Step 9 by the route
of `eventually_exists_chamberTunedPair_stop_law_le_add_three_mul`; the existential charge ceiling
of the identification, `1 - ε < α`, the `‖·‖^x` size clause not restated, the readings of the
labels RV115-b and RV133-u); the ceiling `ē` is the least of the two ceilings and `N_A(e, i)` is
enlarged to `N_A(e, i) ≥ 3`, not printed numbers. The clauses of the identification are its
statement text after its frame, copied verbatim, with `m̄ = L^{-i}`, `r = 2`, `p_0 = 9` bound by
`let`.
**The anchor of Proposition 6.2 (a) at the print's `P_N(e)`: on the whole range of the anchor the
pair is the pair of the unique fixed point of eq:rgfl-fixed-point-map** (QED3_supplement.tex
4c4750b l.4911–4912; QED3.tex 31a47c5 `P_N(e)` l.13738–13747, the construction
l.13669–13701): eventually in `m`, one ceiling `ē`, one `C_W ≥ 0` and thresholds `N_A(e, i)` such
that for `e L^{i/2} ≤ ē` and `N ≥ N_A(e, i)`: (1) `φ_N(L^{-i}) ≥ -C_W e²`, the anchor of
`eventually_exists_neg_mul_sq_le_chamberTunedPair`; (2) at `m̄ = L^{-i}`, `v_K = -log(e √h)`,
`T = m + i_0`, `K = N + log_L h`, every clause of
`eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint` at the same constants, so the pair
of (1) is the initial mass and the backward vacuum at `j = 0` of the tuned trajectory, the only
trajectory in `𝓑` with `m_t = 0`, `E_0 = 0` and the two recursions. The range lies in the frame
of the identification: at `m̄ = L^{-i}` the class index is `h = L^i`
(`toNat_intLog_inv_eq_of_mem_class`), so `e √h = e L^{i/2}`, and `N + i ≥ N ≥ 3`. Proof: the
anchor and the identification at one block exponent, with `ē ↦ min ē ē_id` and
`N_A ↦ max N_A 3`. -/
theorem eventually_exists_neg_mul_sq_le_chamberTunedPair_fixedPoint {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α) :
    ∀ᶠ m in atTop, ∃ (ē CW : ℝ) (NA : ℝ → ℕ → ℕ), 0 < ē ∧ 0 ≤ CW ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē → ∀ N : ℕ, NA e i ≤ N →
        -(CW * e ^ 2) ≤ ((L : ℝ) ^ i)⁻¹ + (L : ℝ) ^ N *
          (chamberTunedPair ρ L m 2 ε α κd bE ((L : ℝ) ^ i)⁻¹ ((9 : ℕ) : ℝ) N e).1 ∧
      let mbar : ℝ := ((L : ℝ) ^ i)⁻¹
      ∀ (vK : ℝ) (T K : ℕ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      T = m + depthSizeExp L 2 vK 0 → K = N + (Int.log L mbar⁻¹).toNat →
    let r : ℕ := 2
    let p0 : ℝ := ((9 : ℕ) : ℝ)
    let t := stopLevel L m r T K vK
    let mj := tunedFlowMass t L (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε))
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    let Ej := tunedFlowActivity t L
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε))
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    K ≤ stopLevel L m r T K vK + 1 ∧
    (1 ≤ stopLevel L m r T K vK ∧ stopLevel L m r T K vK ≤ K ∧
      (∀ i < stopLevel L m r T K vK, 1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧
        m + 2 ≤ T + (K - (i + 1))) ∧
      (∀ j, j + 1 < stopLevel L m r T K vK →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (j + 1 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    haveI hd : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦
        S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
        ∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd (j + 1)),
          |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
          ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (j + 1))
              (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3))
              (chamberSingleStepActivity ρ L α bE (L ^ m) (j + 1) (chamberFlowSide L m T K (j + 1))
                (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) μ E.1.1) ∧
            chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 (j + 1) μ E =
      chamberRealSingleActivitySpace.castSide (pow_succ' L (j + 1)).symm
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
          rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F) ∧
      (∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (0 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
        ∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd 0),
          |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0)
              (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 3))
              (fun Y A ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                  (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                      L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                    (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                  (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                  (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                    (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                      (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                      (Real.exp (-depthLogCharge L vK K))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y (A, 0) +
                levelZeroSingleScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                  (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                    (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                  (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                  (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                  (Real.exp (-depthLogCharge L vK K)) α
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                  (depthLogCharge L vK K ^ p0)
                  (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                    activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                      (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) Y A) ∧
            chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 0 μ E =
      chamberRealSingleActivitySpace.castSide (by ring)
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K = K - (0 + 1) + 1 := by omega
          rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
            ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F)) ∧
      ((∀ j < stopLevel L m r T K vK, ∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd j),
        |μ| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) →
        ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
        ‖chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j μ E‖ ≤
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) *
            (‖E‖ / Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) / 16 +
              2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε)) ∧
      ∀ j < stopLevel L m r T K vK, ∀ (μ μ' : ℝ) (E E' : chamberFlowSpace L m T K vK ε α κd j),
        |μ| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) →
        |μ'| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) →
        ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
        ‖E'‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
        ‖chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j μ E -
            chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j μ' E'‖ ≤
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) *
            (‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) / 16 +
              Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε *
                (|μ - μ'| / Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) +
                  ‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε)))) ∧
      chamberTunedPair ρ L m r ε α κd bE mbar p0 N e =
        (mj 0, -∑ i ∈ Finset.range t, (((L : ℝ) ^ 3)⁻¹) ^ i *
          (chamberFlowVacuum L m T K vK ε α κd i (Ej i) +
            sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K i)
              (depthLogCharge L vK (K - i) ^ p0))) ∧
      mj t = 0 ∧ Ej 0 = 0 ∧
      (∀ j ≤ t, |mj j| ≤ 1 / 8 * Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) ∧
        ‖Ej j‖ ≤ 4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ∧
        ‖Ej j‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε)) ∧
      (∀ j < t, mj j = (L : ℝ)⁻¹ * mj (j + 1) - chamberFlowMass L m T K vK ε α κd j (Ej j) ∧
        Ej (j + 1) = chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j (mj j) (Ej j)) ∧
      ∀ (m' : ℕ → ℝ) (E' : ∀ j, chamberFlowSpace L m T K vK ε α κd j),
        (∀ j ≤ t, |m' j| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε)) →
        (∀ j ≤ t, ‖E' j‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε)) →
        m' t = 0 → E' 0 = 0 →
        (∀ j < t, m' j = (L : ℝ)⁻¹ * m' (j + 1) - chamberFlowMass L m T K vK ε α κd j (E' j) ∧
          E' (j + 1) = chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j (m' j) (E' j)) →
        ∀ j ≤ t, m' j = mj j ∧ E' j = Ej j := by
  have hL1n : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have hpow : ∀ k : ℕ, (0 : ℝ) < (L : ℝ) ^ k := fun k ↦ pow_pos (by linarith) k
  refine ((eventually_exists_neg_mul_sq_le_chamberTunedPair hρ hρ1 L hL hLfl hα0 hα1 bE hbE κd
      hκd1 hκd2 ε hε hε1 hεα).and
    (eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint hρ hρ1.le L hL hLfl hα0 hα1 bE
      hbE κd hκd1 hκd2 ε hε hε1 hεα ((9 : ℕ) : ℝ) 2 le_rfl)).mono fun m hm ↦ ?_
  refine hm.1.elim fun ē hA ↦ hA.elim fun CW hA ↦ hA.elim fun NA hA ↦
    hm.2.elim fun ē' hē' ↦ ?_
  refine ⟨min ē ē', CW, fun e i ↦ max (NA e i) 3, lt_min hA.1 hē'.1, hA.2.1,
    fun e he i hi N hN ↦ ⟨hA.2.2 e he i (hi.trans (min_le_left _ _)) N
      ((le_max_left _ _).trans hN), ?_⟩⟩
  have hmb1 : ((L : ℝ) ^ (i + 1))⁻¹ < ((L : ℝ) ^ i)⁻¹ := by
    rw [inv_lt_inv₀ (hpow _) (hpow _)]
    exact pow_lt_pow_right₀ hL1 (Nat.lt_succ_self _)
  have hidx : (Int.log L (((L : ℝ) ^ i)⁻¹)⁻¹).toNat = i :=
    toNat_intLog_inv_eq_of_mem_class hL1n hmb1 le_rfl
  have hceil : e * √(L ^ (Int.log L (((L : ℝ) ^ i)⁻¹)⁻¹).toNat : ℕ) ≤ ē' := by
    rw [hidx, Nat.cast_pow]
    exact hi.trans (min_le_right _ _)
  exact hē'.2 ((L : ℝ) ^ i)⁻¹ (inv_pos.2 (hpow i)) N e he hceil
    (((le_max_right _ _).trans hN).trans (Nat.le_add_right _ _))

/-- NOT shown, said first: a value of the first component different from zero; the basis and the
order families are obtained by choice (`exists_isReflectionEigenbasis`, a well-order of every
type); the block exponent `m`, the ceiling `ē`, `C_W` and `N_A` are those the joined statement
chooses (they are existential), and the class top `i = 0` is one choice.

**JOINT WITNESS of the joined anchor at the regime of the tuned construction** (`ρ = 1/2`,
`ε = orderedEpsilon`, `α = 399/400`, `κ_d = 7 κ₀ + 7`): there are `L = 3^800`, a reflection
eigenbasis, the four order families (well orders), a block exponent `m` beyond the threshold,
`C_W ≥ 0`, the charge `e = ē > 0` at the ceiling and the cutoff `N = max(N_A(e, 0), 3)` such
that, at the class top `i = 0` (`m̄ = 1`, `h = 1`), `v_K = -log(e √h)`, `T = m + i_0`,
`K = N + log_L h`, ALL hypotheses of `eventually_exists_neg_mul_sq_le_chamberTunedPair_fixedPoint`
hold together (the frame, `e L^{0/2} ≤ ē`, `N ≥ N_A(e, 0)`) and two of its conclusions are
displayed: the anchor and `k_* ≥ 2`.
REGIME-DEPENDENT hypotheses: the flow parameter condition (large `L`: witnessed at `3^800`), the
window of `κ_d` (from `L ≥ 8`, compiled here), `ρ < 1` (`ρ = 1/2`), the ceiling on the charge
(the charge at the ceiling) and `N ≥ N_A(e, i)` (with `N ≥ 3`). -/
example : ∃ (L : ℕ) (_ : NeZero L)
    (bE : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L))) ℝ
      (blockAxialKernel (Fin 3) L))
    (_ : ∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2)))
    (_ : ∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c)))
    (_ : ∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2)))
    (_ : ∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))),
    L = 3 ^ 800 ∧ Odd L ∧
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
    IsReflectionEigenbasis bE ∧
    ∃ (m : ℕ) (CW e vK : ℝ) (N T K : ℕ), 0 ≤ CW ∧ 0 < e ∧ 3 ≤ N ∧
      vK = -Real.log (e * √(L ^ (Int.log L ((L : ℝ) ^ 0)⁻¹⁻¹).toNat : ℕ)) ∧
      T = m + depthSizeExp L 2 vK 0 ∧ K = N + (Int.log L ((L : ℝ) ^ 0)⁻¹⁻¹).toNat ∧
      -(CW * e ^ 2) ≤ ((L : ℝ) ^ 0)⁻¹ + (L : ℝ) ^ N *
        (chamberTunedPair (1 / 2) L m 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE
          ((L : ℝ) ^ 0)⁻¹ ((9 : ℕ) : ℝ) N e).1 ∧
      2 ≤ stopLevel L m 2 T K vK := by
  obtain ⟨L, hL800⟩ : ∃ L : ℕ, L = 3 ^ 800 := ⟨_, rfl⟩
  have hLo : Odd L := by
    rw [hL800]
    exact Odd.pow (⟨1, rfl⟩ : Odd (3 : ℕ))
  have : NeZero L := ⟨hLo.pos.ne'⟩
  have hfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 := by
    rw [hL800]
    exact flowParameter_le_at_three_pow_eight_hundred
  obtain ⟨bE, hbE⟩ := exists_isReflectionEigenbasis (ι := Fin 3) hLo
  let i1 : ∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2)) :=
    fun _ _ ↦ IsWellOrder.linearOrder WellOrderingRel
  let i2 : ∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c)) :=
    fun _ _ _ ↦ IsWellOrder.linearOrder WellOrderingRel
  let i3 : ∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2)) :=
    fun _ ↦ IsWellOrder.linearOrder WellOrderingRel
  let i4 : ∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2)) :=
    fun _ ↦ IsWellOrder.linearOrder WellOrderingRel
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  have hεα : 1 - orderedEpsilon < 399 / 400 := by norm_num [orderedEpsilon]
  have hα0 : (0 : ℝ) ≤ 399 / 400 := by norm_num
  have hα1 : (399 / 400 : ℝ) < 1 := by norm_num
  have hL8r : (8 : ℝ) ≤ L := by
    exact_mod_cast le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hfl).1
  have hκd : (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hL8r)
      (by linarith only [Polymer.decay₀_nonneg] : (0 : ℝ) ≤ decay₀ + 3), Polymer.decay₀_nonneg]
  refine (eventually_exists_neg_mul_sq_le_chamberTunedPair_fixedPoint (ρ := 1 / 2)
    (by norm_num) (by norm_num) L hLo hfl hα0 hα1 bE hbE (7 * decay₀ + 7) le_rfl hκd
    orderedEpsilon hε0 hε1 hεα).exists.elim fun m hm ↦
    hm.elim fun ē hē ↦ hē.elim fun CW hē ↦ hē.elim fun NA hA ↦ ?_
  have hi : ē * Real.sqrt ((L : ℝ) ^ 0) ≤ ē := by rw [pow_zero, Real.sqrt_one, mul_one]
  have h := hA.2.2 ē hA.1 0 hi (max (NA ē 0) 3) (le_max_left _ _)
  have h2 := h.2 _ _ _ rfl rfl rfl
  have hK := h2.1
  have h3 : 3 ≤ max (NA ē 0) 3 := le_max_right _ _
  exact ⟨L, inferInstance, bE, i1, i2, i3, i4, hL800, hLo, hfl, hbE, m, CW, ē, _,
    max (NA ē 0) 3, _, _, hA.2.1, hA.1, h3, rfl, rfl, rfl, h.1, by omega⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.eventually_exists_chamberTunedPair_stop_ae_isUnit_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_exists_chamberTunedPair_stop_ae_isUnit_det

/-- info:
'AbelianGauge.eventually_mul_cube_exceptional_bound_stopLevel_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_mul_cube_exceptional_bound_stopLevel_le

/-- info:
'AbelianGauge.eventually_exists_pair_chamberTunedPair_stop_compl_towerLandauGood_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_exists_pair_chamberTunedPair_stop_compl_towerLandauGood_le

/-- info:
'AbelianGauge.eventually_exists_chamberTunedPair_goodPair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_exists_chamberTunedPair_goodPair

/-- info:
'AbelianGauge.eventually_exists_neg_mul_sq_le_chamberTunedPair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_exists_neg_mul_sq_le_chamberTunedPair

/-- info:
'AbelianGauge.eventually_exists_chamberTunedPair_half_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_exists_chamberTunedPair_half_le

/-- info:
'AbelianGauge.eventually_exists_chamberTunedPair_half_le_fixedPoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_exists_chamberTunedPair_half_le_fixedPoint

/-- info:
'AbelianGauge.eventually_exists_neg_mul_sq_le_chamberTunedPair_fixedPoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_exists_neg_mul_sq_le_chamberTunedPair_fixedPoint
