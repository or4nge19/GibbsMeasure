/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDeterminantMean
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerTunedAnchor

/-!
# The two determinant laws compared at the tuned pair of a class top

QED3_supplement.tex 4c4750b, proof of Proposition 6.2, Step 9 (l.5343–5358), at the data of the
anchor `eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair` (TowerTunedAnchor.lean):
the class top `m̄ = L^{-i}`, `v_K = -log(e L^{i/2})`, `K = N + i`, `T = n + i_0`, the stop level
`k_⋆ = j + 1`, the terminal field `c_{k⋆} A + (c_{k⋆} θ/(e_⋆ ℓ_⋆)) ∘ dir`. This file owns

* `AbelianGauge.eventually_exists_chamberTunedPair_stop_law_le_add_three_mul`: the Step 9
  conjunct of the binder `hgood` of that anchor, for every coclosed `A` of mean zero with
  `|dA|_∞ ≤ r_1 ≤ 1`, every `θ` and every Borel set, with `P₀` the quotient
  `(∫_S 1_{Gᶜ} Re(det B det 𝒟)) / Re ∫_S det B det 𝒟`; no premise;
* its WITNESS at a nonzero coclosed field (an `example` after it);
* `AbelianGauge.eventually_exists_chamberTunedPair_stop_setIntegral_norm_det_pos`: both
  denominators of that conjunct, `∫_S |det B|` and `Re ∫_S det B det 𝒟`, are positive.

It is the instance of
`exists_constants_forall_chamberTunedFlowPair_stop_law_le_add_three_mul_bdd` at a ceiling of the
terminal ceiling set (`exists_min_mem_terminalCeilingSet_of_one_le`); that statement departs
from the print's route (no comparison with `det D_{k⋆}(c_θ)`, l.5348), and so does this one.

Nothing here is a claim about a mass gap.

## References

* QED3_supplement.tex 4c4750b: l.5130–5136, l.5292, l.5343–5358.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- DEPARTS FROM THE PRINT'S ROUTE, said first: as
`exists_constants_forall_chamberTunedFlowPair_stop_law_le_add_three_mul_bdd`, of which this is
an instance, it makes no statement about `det D_{k⋆}(c_θ)` (QED3_supplement.tex 4c4750b l.5348,
l.5352); the reference of the remainder and of (K23) is `D_{k⋆}(𝒜')`. WEAKER than the print
also by the class tops `m̄ = L^{-i}`, the eventual block exponent `n` and `r = 2`.
**The Step 9 conjunct of the good pair, in the letters of the anchor** (l.5343–5358; the
conjunct `𝖯^{A'}(𝒢ᶜ) ≤ e_⋆^{5/4-12ε} + 3 P₀` of the binder `hgood` of
`eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair`): eventually in `n` there is a
ceiling `ē > 0` such that for `e L^{i/2} ≤ ē`, every cutoff `N + i ≥ 3`, at the stop level
`k_⋆ = j + 1` of `P_N(e)` at the class top, for every `r_1 ∈ [0, 1]`, every `θ`, every coclosed
`A` of mean zero with `|dA|_∞ ≤ r_1` and every Borel set `G` of the box coordinates:
`(∫_{S∖G} |det B|) / ∫_S |det B| ≤ e_⋆^{5/4-12ε} + 3 P₀` with
`P₀ = (∫_S 1_{Gᶜ} Re(det B det 𝒟)) / Re ∫_S det B det 𝒟`, `B` and `𝒟` the blocked and the coarse
operator of the tower at the field `c_{k⋆} A + (c_{k⋆} tw) ∘ dir` of `hgood`. No premise: the
ceiling of the terminal ceiling set is `exists_min_mem_terminalCeilingSet_of_one_le` at
`C_0 = terminalCalibConst C_P γ_P 𝒮 1`, the field of the frame is `c_{k⋆} (A + tw ∘ dir)`
(`smul_add`), and a coclosed `A` enters the frame through
`coclosed_mem_terminalSmall_and_abs_le` with `P = r_1`. In `hgood` the number `P₀` is this
quotient at `G = 𝒢` once Step 7 bounds it (the law matching identifies it with
`𝖯^{0,A'}(𝒢ᶜ)`). -/
theorem eventually_exists_chamberTunedPair_stop_law_le_add_three_mul {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α) (p0 : ℝ) (hp0 : 1 ≤ p0) :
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
        let B := fun z ↦ towerBlockedOperator L chamberGamma w ρ k Ns q
          (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
          (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
            (towerCurlScale L (Fin 3) k • tw) l.dir) (ζ z)
        let Dc := fun z ↦ towerCoarseOperator L chamberGamma w ρ k Ns q
          (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
          (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
            (towerCurlScale L (Fin 3) k • tw) l.dir) (ζ z)
        ∀ G : Set (TowerBasisIndex (Fin 3) L κb Ns k → ℝ), MeasurableSet G →
          (∫ z in S \ G, ‖(B z).det‖ ∂ν) / (∫ z in S, ‖(B z).det‖ ∂ν) ≤
            es ^ (5 / 4 - 12 * ε) +
              3 * ((∫ z in S, (Gᶜ).indicator (fun _ ↦ (1 : ℝ)) z *
                  ((B z).det * (Dc z).det).re ∂ν) /
                (∫ z in S, (B z).det * (Dc z).det ∂ν).re) := by
  obtain ⟨CP, γP, -, -, 𝒮, h𝒮, H9⟩ :=
    exists_constants_forall_chamberTunedFlowPair_stop_law_le_add_three_mul_bdd hρ hρ1 hα0 hα1
  have hL1n : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have hC0 : 1 ≤ terminalCalibConst CP γP 𝒮 1 :=
    one_le_terminalCalibConst CP γP (zero_le_one.trans h𝒮) one_pos
  filter_upwards [H9 L hL bE hbE hLfl κd hκd1 hκd2 ε hε hε1 hεα p0] with n hn
  obtain ⟨ē₁, hē₁, HA⟩ := hn
  -- a ceiling of the terminal ceiling set at `C₀ = terminalCalibConst C_P γ_P 𝒮 1`
  obtain ⟨V₁, -, he'⟩ := exists_min_mem_terminalCeilingSet_of_one_le hε
    (show ε ≤ orderedEpsilon from hε1) (by omega : 2 ≤ L) (M := (L : ℝ) ^ n)
    (one_le_pow₀ hL1.le) hC0 orderedKZero 0 (gammaSigma := 1) one_pos (eBar0 := 1) one_pos
  refine ⟨min ē₁ (min 1 (min (1 / 3) (Real.exp (-V₁)))), lt_min hē₁ he'.1, ?_⟩
  intro e he i hei N hNi x v T j hj k Ns q es μN w S ν ζ r₁ hr0 hr1 θ A hdiv hmean hcurl tw B Dc
    G hG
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
  have H := (HA (CF := 𝒮) (γF := 1) le_rfl one_pos (by norm_num) T (N + i) v x 1 0 1 _ le_rfl
    zero_le_one he' hvK hT hK hp0 hx0 hstop j hj r₁ hr0 hP θ A hAs hdm hsup).2 G hG
  -- the field `c_k (A + c_θ) = c_k A + c_k c_θ`
  have hF : towerCurlScale L (Fin 3) k •
      (A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦ tw l.dir) =
      towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
        (towerCurlScale L (Fin 3) k • tw) l.dir :=
    smul_add _ _ _
  dsimp only [B, Dc]
  rw [← hF]
  exact H

/-- WITNESS (ruling 452; the hypotheses of
`eventually_exists_chamberTunedPair_stop_law_le_add_three_mul` met together at a NONZERO
coclosed field with nonzero curvature, at the letters of the anchor): eventually in `n`, below
the same ceiling, at every class top and cutoff and at the stop level, there is a coclosed
`A ≠ 0` of mean zero with `|dA|_∞ ≤ 1` (`exists_ne_zero_divergence_eq_zero_abs_curl_le`; the
unit side `ℓ_⋆` exceeds `1`), and for every `θ` and every Borel set the conclusion holds at it
(`r_1 = 1`). -/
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
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α) (p0 : ℝ) (hp0 : 1 ≤ p0) :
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
        let B := fun z ↦ towerBlockedOperator L chamberGamma w ρ k Ns q
          (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
          (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
            (towerCurlScale L (Fin 3) k • tw) l.dir) (ζ z)
        let Dc := fun z ↦ towerCoarseOperator L chamberGamma w ρ k Ns q
          (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
          (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
            (towerCurlScale L (Fin 3) k • tw) l.dir) (ζ z)
        ∀ G : Set (TowerBasisIndex (Fin 3) L κb Ns k → ℝ), MeasurableSet G →
          (∫ z in S \ G, ‖(B z).det‖ ∂ν) / (∫ z in S, ‖(B z).det‖ ∂ν) ≤
            es ^ (5 / 4 - 12 * ε) +
              3 * ((∫ z in S, (Gᶜ).indicator (fun _ ↦ (1 : ℝ)) z *
                  ((B z).det * (Dc z).det).re ∂ν) /
                (∫ z in S, (B z).det * (Dc z).det ∂ν).re) := by
  filter_upwards [eventually_exists_chamberTunedPair_stop_law_le_add_three_mul hρ hρ1 L hL hLfl
    hα0 hα1 bE hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0] with n hn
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

/-- WEAKER than the print by the class tops, the eventual block exponent and `r = 2`, as
`eventually_exists_chamberTunedPair_stop_law_le_add_three_mul`. **Both denominators of the Step 9
conjunct are positive** (QED3_supplement.tex 4c4750b l.5160–5166: "Both measures can be
normalised"), in the letters of the anchor: eventually in `n`, below a ceiling, at every class
top, cutoff `N + i ≥ 3` and stop level, for every `r_1 ∈ [0, 1]`, every `θ` and every coclosed
`A` of mean zero with `|dA|_∞ ≤ r_1`: `0 < ∫_S |det B|` and `0 < Re ∫_S det B det 𝒟`, so the
two quotients of that statement are quotients by positive numbers. Proof: the first is Step 1
(ii) (`exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd`); the second integral
is `∫_S |det B| |det 𝒟| ≥ 0` (`ae_norm_det_towerBlockedOperator_mul_norm_det_eq_re`), and if it
vanished the Step 9 conjunct at the empty set would read `1 ≤ e_⋆^{5/4-12ε} < 1`. -/
theorem eventually_exists_chamberTunedPair_stop_setIntegral_norm_det_pos {ρ : ℝ} (hρ : 0 < ρ)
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
        let B := fun z ↦ towerBlockedOperator L chamberGamma w ρ k Ns q
          (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
          (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
            (towerCurlScale L (Fin 3) k • tw) l.dir) (ζ z)
        let Dc := fun z ↦ towerCoarseOperator L chamberGamma w ρ k Ns q
          (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
          (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
            (towerCurlScale L (Fin 3) k • tw) l.dir) (ζ z)
        0 < ∫ z in S, ‖(B z).det‖ ∂ν ∧
          0 < (∫ z in S, (B z).det * (Dc z).det ∂ν).re := by
  obtain ⟨CP, γP, -, -, 𝒮, h𝒮, HV⟩ :=
    exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd hρ hρ1 hα0 hα1
  have hL1n : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have hC0 : 1 ≤ terminalCalibConst CP γP 𝒮 1 :=
    one_le_terminalCalibConst CP γP (zero_le_one.trans h𝒮) one_pos
  have key : ∀ a b E X Dn : ℝ, 0 < b → a = b → Dn = 0 → E < 1 →
      ¬a / b ≤ E + 3 * (X / Dn) := by
    intro a b E X Dn hb hab hD hE h
    subst hab hD
    rw [div_zero, mul_zero, add_zero, div_self hb.ne'] at h
    linarith only [h, hE]
  filter_upwards [HV L hL bE hbE hLfl κd hκd1 hκd2 ε hε hε1 hεα p0,
    eventually_exists_chamberTunedPair_stop_law_le_add_three_mul hρ hρ1 L hL hLfl hα0 hα1 bE hbE
      κd hκd1 hκd2 ε hε hε1 hεα p0 hp0] with n hn h9
  obtain ⟨ē₁, hē₁, HA⟩ := hn
  obtain ⟨ē₉, hē₉, H9⟩ := h9
  obtain ⟨V₁, -, he'⟩ := exists_min_mem_terminalCeilingSet_of_one_le hε
    (show ε ≤ orderedEpsilon from hε1) (by omega : 2 ≤ L) (M := (L : ℝ) ^ n)
    (one_le_pow₀ hL1.le) hC0 orderedKZero 0 (gammaSigma := 1) one_pos (eBar0 := 1) one_pos
  refine ⟨min (min ē₁ ē₉) (min 1 (min (1 / 3) (Real.exp (-V₁)))),
    lt_min (lt_min hē₁ hē₉) he'.1, ?_⟩
  intro e he i hei N hNi x v T j hj k Ns q es μN w S ν ζ r₁ hr0 hr1 θ A hdiv hmean hcurl tw B Dc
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
      (hev.trans_le (hei.trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hlog : v ≤ depthLogCharge L v (N + i - (j + 1)) := le_depthLogCharge hL1n.le _
  have hP : r₁ ≤ depthLogCharge L v (N + i - (j + 1)) ^ 19 :=
    hr1.trans (one_le_pow₀ (by linarith only [hlog, h8K]))
  obtain ⟨hAs, hdm, hsup⟩ := coclosed_mem_terminalSmall_and_abs_le hdiv hmean hcurl
  -- the weight `∫_S |det B|` of Step 1 (ii) is positive
  have hI := (HA (CF := 𝒮) (γF := 1) le_rfl one_pos (by norm_num) T (N + i) v x 1 0 1 _ le_rfl
    zero_le_one he' hvK hT hK hp0 hx0 hstop j hj r₁ hr0 hP θ A hAs hdm hsup).2.2.2.2.2.1
  have hF : towerCurlScale L (Fin 3) k •
      (A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦ tw l.dir) =
      towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
        (towerCurlScale L (Fin 3) k • tw) l.dir :=
    smul_add _ _ _
  have hI' : 0 < ∫ z in S, ‖(B z).det‖ ∂ν := by
    dsimp only [B]
    rw [← hF]
    exact hI
  have hex : ∃ z₀, (B z₀).det ≠ 0 := by
    by_contra hcon
    exact hI'.ne' (setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦
      (congrArg norm (not_not.1 (not_exists.1 hcon z))).trans norm_zero)
  obtain ⟨z₀, hz₀⟩ := hex
  -- the second weight is `∫_S |det B| |det 𝒟| ≥ 0`
  have hFc := integrableOn_det_towerBlockedOperator_mul_det L bE ρ q
    (fun _ ↦ Real.pi / q) (depthMass L x (N + i)) hL1n hρ.le
    (chamberTunedFlowPair L n T (N + i) v ε α κd ρ bE x p0 2).1 j Ns
    (fun t : Fin (j + 1) ↦ depthLogCharge L v (N + i - (j - (t : ℕ))) ^ p0)
    (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
      (towerCurlScale L (Fin 3) k • tw) l.dir) hz₀
  have hpt := ae_norm_det_towerBlockedOperator_mul_norm_det_eq_re L bE ρ q
    (fun _ ↦ Real.pi / q) hL1n μN k Ns
    (fun t : Fin k ↦ depthLogCharge L v (N + i - (j - (t : ℕ))) ^ p0)
    (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
      (towerCurlScale L (Fin 3) k • tw) l.dir) hz₀
  have e2 : ∫ z in S, ‖(B z).det‖ * ‖(Dc z).det‖ ∂ν =
      (∫ z in S, (B z).det * (Dc z).det ∂ν).re :=
    (setIntegral_sdiff_eq_setIntegral_indicator_mul_re (ν := ν) (S := S) MeasurableSet.empty
      (W := fun z ↦ ‖(B z).det‖ * ‖(Dc z).det‖) (F := fun z ↦ (B z).det * (Dc z).det)
      hFc hpt).2
  have hD0 : 0 ≤ (∫ z in S, (B z).det * (Dc z).det ∂ν).re :=
    le_of_le_of_eq (integral_nonneg fun z ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) e2
  -- if it vanished, Step 9 at the empty set would read `1 ≤ e_⋆^{5/4-12ε} < 1`
  have hE1 : es ^ (5 / 4 - 12 * ε) < 1 :=
    Real.rpow_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (neg_neg_of_pos (lt_of_lt_of_le hv0 hlog)))
      (by linarith only [hε1])
  have hS0 : ∫ z in S \ ∅, ‖(B z).det‖ ∂ν = ∫ z in S, ‖(B z).det‖ ∂ν := by
    rw [Set.sdiff_empty]
  exact ⟨hI', lt_of_le_of_ne hD0 fun h0 ↦ key _ _ _ _ _ hI' hS0 h0.symm hE1
    (H9 e he i (hei.trans ((min_le_left _ _).trans (min_le_right _ _))) N hNi j hj r₁ hr0 hr1 θ
      A hdiv hmean hcurl ∅ MeasurableSet.empty)⟩


end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.eventually_exists_chamberTunedPair_stop_law_le_add_three_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_exists_chamberTunedPair_stop_law_le_add_three_mul

/-- info:
'AbelianGauge.eventually_exists_chamberTunedPair_stop_setIntegral_norm_det_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_exists_chamberTunedPair_stop_setIntegral_norm_det_pos
