/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianTreeLog
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeLogBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.RealCovarianceDecay
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverseBridge
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMixedDerivTreeNorm
public import GibbsMeasure.Mathlib.Analysis.Complex.BranchLogRoot

/-!
# The tree representation of the normalized logarithm at the terminal density

QED3.tex 31a47c5, proof of prop:interacting-mixed-logarithm (l.18991–18995): "The tree
representation and uniqueness of the normalized logarithm give
`𝒢(t) = ∑_X 𝔓_*(X, 𝒞(t)) + W(t) - W(0)`", with the real Gaussian factor
eq:interacting-real-Gaussian-factor (l.18510–18513), the tree logarithm
`Z_tm(t) = det D_*(𝒜) e^{W(t)}` (l.18801) and the uniqueness of the continuous logarithm of the
terminal ratio (prop:interacting-factor, l.18104–18107, proof l.18148–18153). The reference frame
(`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`) carries this as its premise
`hrep`, with `D` given by its premise `hD`.

* `AbelianGauge.eq_add_sub_of_eq_mul_exp_add`: the uniqueness step at the data level (a continuous
  logarithm of `Y(t)/Y(0)` vanishing at `0` is `D + W - W(0)` when `Y = κ₀ e^{D + W}`, `D(0) = 0`);
  `..._witness` at a non-constant logarithm.
* `AbelianGauge.chamberStepInteraction_zero_eq_sum_map` (ChamberInputDensity.lean): at zero mass
  the evaluated interaction is the sum of the activities substituted by the field maps (the form
  `∑_X E^a(X)[H Ψ]` of the frame's `V_+`).
* `AbelianGauge.coarseOperatorC_linkPhaseC_ofReal_eq_circle`: the level-`k` coarse operator at a
  real link field in the `U(1)` form of the covariance statements (for the composition with the
  tree logarithm `analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle`).
* `AbelianGauge.chamberTerminalDensity_eq_mul_exp_add_treeLog`: the Gaussian factor and the tree
  logarithm `y(𝒞(t)) = e^{-ε^v N³} (det D(𝒞(0)) / det D_k(A_χ)) e^{∑_X 𝔓(X, 𝒞(t)) + W(t)}` at one
  mark, a REDUCTION to the first line of eq:interacting-differentiated-norms at that mark with the
  tree smallness; `..._witness` at zero mass, no polymers and the mark `0`.
* `AbelianGauge.chamberTerminalDensity_eq_mul_exp_add_treeLog_sub`: the terminal ratio is
  `e^{𝒢(t)}` for `𝒢 = ∑_X 𝔓(X, 𝒞(·)) + W - W(0)` at one mark (the frame's `S_hG` at one field), a
  REDUCTION to the first line at the mark and at `0`, with `∑_X 𝔓(X, 𝒞(0)) = 0`.
* `AbelianGauge.norm_treeLog_le_of_treeRootNorm`: `|W(t)| ≤ |V_0(t)| + 2 |X × 2| r̄` at one mark, a
  REDUCTION to the first line at that mark with the tree smallness.
* `AbelianGauge.eq_add_treeLog_sub_of_chamberTerminalDensity`: the tree representation at the
  terminal density of the level-`k` data at every vacuum energy and mass, a REDUCTION to the first
  line of eq:interacting-differentiated-norms on the set of marks with the tree smallness, the
  vanishing of the polymer sum at zero and the continuity of the polymer sum and of `W`.

## References

* QED3.tex 31a47c5: l.18066–18107, l.18148–18153, l.18499–18513, l.18792–18809, l.18991–18995.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace
  AffineSignedPerm

namespace AbelianGauge

open Extraction

/-- **The uniqueness of the normalized logarithm, data level**, by the uniqueness of continuous
logarithms `Complex.eqOn_of_exp_comp_eqOn` (QED3.tex 31a47c5 l.18148–18153:
"Two continuous logarithms differ by a constant in `2πiℤ` on the connected polydisc; their value
at zero proves uniqueness", used at l.18991–18995): on a preconnected set `U ∋ 0` of marks, if
`Y(t) = κ₀ e^{D(t) + W(t)}` with `κ₀ ≠ 0` and `D(0) = 0`, and `G` is a continuous logarithm of
the ratio, `Y(t) = Y(0) e^{G(t)}` with `G(0) = 0`, while `D` and `W` are continuous, then
`G = D + W - W(0)` on `U`. -/
theorem eq_add_sub_of_eq_mul_exp_add {σ : Type*} {U : Set (σ → ℂ)} (hU : IsPreconnected U)
    (h0 : (0 : σ → ℂ) ∈ U) {Y G D W : (σ → ℂ) → ℂ} {κ₀ : ℂ} (hκ₀ : κ₀ ≠ 0)
    (hY : ∀ t ∈ U, Y t = κ₀ * Complex.exp (D t + W t)) (hD0 : D 0 = 0)
    (hG : ∀ t ∈ U, Y t = Y 0 * Complex.exp (G t)) (hG0 : G 0 = 0)
    (hGc : ContinuousOn G U) (hDc : ContinuousOn D U) (hWc : ContinuousOn W U) :
    ∀ t ∈ U, G t = D t + W t - W 0 := by
  have he : Set.EqOn (Complex.exp ∘ G) (Complex.exp ∘ fun t ↦ D t + W t - W 0) U :=
    fun t ht ↦ by
      have h1 := hG t ht
      rw [hY t ht, hY 0 h0, hD0, zero_add, mul_assoc] at h1
      have h2 := mul_left_cancel₀ hκ₀ h1
      simp only [Function.comp_apply]
      rw [Complex.exp_sub, h2, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have h := Complex.eqOn_of_exp_comp_eqOn hU hGc ((hDc.add hWc).sub continuousOn_const) he h0
    (by simp [hG0, hD0])
  exact fun t ht ↦ h ht

/-- **Witness at a non-constant logarithm** for `eq_add_sub_of_eq_mul_exp_add`: on all of
`Unit → ℂ`, `Y(t) = e^{t ()}`, `G(t) = W(t) = t ()`, `D = 0`, `κ₀ = 1` satisfy the hypotheses,
and `G` is not constant. -/
theorem eq_add_sub_of_eq_mul_exp_add_witness :
    IsPreconnected (Set.univ : Set (Unit → ℂ)) ∧ (1 : ℂ) ≠ 0 ∧
      (∀ t ∈ (Set.univ : Set (Unit → ℂ)),
        Complex.exp (t ()) = 1 * Complex.exp ((fun _ : Unit → ℂ ↦ (0 : ℂ)) t + t ())) ∧
      (∀ t ∈ (Set.univ : Set (Unit → ℂ)),
        Complex.exp (t ()) = Complex.exp ((0 : Unit → ℂ) ()) * Complex.exp (t ())) ∧
      (0 : Unit → ℂ) () = 0 ∧ ContinuousOn (fun t : Unit → ℂ ↦ t ()) Set.univ ∧
      (fun t : Unit → ℂ ↦ t ()) (fun _ ↦ 1) ≠ (fun t : Unit → ℂ ↦ t ()) 0 := by
  refine ⟨isPreconnected_univ, one_ne_zero, fun t _ ↦ by simp, fun t _ ↦ by simp, rfl,
    (continuous_apply ()).continuousOn, by simp⟩

/-- **The level-`k` coarse operator at a real link field is the one at its `U(1)` phases**: with
the blocks `torusBlockIndex (L^k) N ∘ siteCast rfl = torusCoarse (L^k) N` and the link phases
`e^{i q r}` of a real field `r` (the form in which `RealCovarianceDecay` and
`TreeLogRealCovariance` state the covariance `D_*(u)⁻¹`). -/
theorem coarseOperatorC_linkPhaseC_ofReal_eq_circle (L k N : ℕ) [NeZero N]
    [NeZero (L ^ k * N)] (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ)
    (ρ η b μ q : ℝ) (r : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ)
    (ψ : (Fin 3 → ZMod (L ^ k * N)) → ℂˣ) :
    coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x)) η b μ
        (linkPhaseC q fun l ↦ (r l : ℂ)) ψ =
      coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) γ w ρ
        (EuclideanSpace.torusCoarse (L ^ k) N) η b μ
        (fun c ↦ ((Circle.exp (q * r (LatticeLink.equivCubicalCell.symm c)) : Circle) : ℂ)) ψ := by
  rw [linkPhaseC_ofReal_eq_circle, torusBlockIndex_siteCast_rfl_eq_torusCoarse]

open Nat in
open scoped Matrix.Norms.L2Operator in
/-- WEAKER THAN THE PRINT, said first: one mark at a time, with the covariance at a lower bound
`0 < b₋ ≤ b_k`, `0 < μ₋ ≤ μ_k`, `μ₋ ≤ 12e`, `0 ≤ ϑ₀ ≤ θ_CT/2`, `h_G = 1 + (b₋⁻¹ + μ₋⁻¹)^{1/2}`,
`α_G = 2b₋⁻¹ + 4eμ₋⁻¹(24/θ_CT)³` (QED3.tex 31a47c5 l.17783–17791), as in
`eq_add_treeLog_sub_of_chamberTerminalDensity`, whose internal step this is.
**The Gaussian factor and the tree logarithm of the terminal density at one mark** (QED3.tex
31a47c5 eq:interacting-real-Gaussian-factor l.18510–18513 and prop:interacting-tree-log l.18801,
`Z_tm(t) = det D_*(𝒜) e^{W(t)}`): for the level-`k` density `y_k^x(A; C)` at every vacuum energy
and mass and every mark `t` at which the first line of eq:interacting-differentiated-norms holds,
`ρ_G(V_+(t); w_δ) ≤ r̄` (l.18534–18536), with the tree smallness `α_G r̄ ≤ 1/2` (l.18521–18527):
`y(𝒞(t)) = e^{-ε^v N³} (det D(𝒞(0)) / det D_k(A_χ)) e^{∑_X 𝔓(X, 𝒞(t)) + W(t)}`, with `D`, `I`,
`V_+` and `W` as in `eq_add_treeLog_sub_of_chamberTerminalDensity`. A REDUCTION to that first line
at the mark `t` and the tree smallness. DISCHARGED: the covariance bounds
eq:interacting-Gaussian-covariance (l.17798–17804) at `D(𝒞(0))⁻¹`
(`l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance`) and the invertibility of
`D(𝒞(0))` and of `D_k(A_χ)`. Proof:
`berezinDensity_eq_exp_mul_exp_tsum_connectedTree_of_treeRootNorm`. -/
theorem chamberTerminalDensity_eq_mul_exp_add_treeLog {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (μk : ℝ) (L : ℕ) [NeZero L] (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) [NeZero N]
    [NeZero (L ^ k * N)] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite (L ^ k * N) → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ)
    (e : ∀ n : ℕ, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s) {bm μm ϑ₀ rbar : ℝ}
    (hbm0 : 0 < bm) (hbm : bm ≤ blockPenaltyCoeff L k) (hμm0 : 0 < μm) (hμm : μm ≤ μk)
    (hμe : μm ≤ 12 * Real.exp 1) (hϑ₀ : 0 ≤ ϑ₀) (hϑ₀θ : ϑ₀ ≤ μm / (12 * Real.exp 1) / 2)
    (dJ : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ)
    (hsmall : (2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3) * rbar ≤
      1 / 2) :
    let Cf : (σ → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ :=
      fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Dop : (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) →
        Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun C ↦ coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) αχ))
        (chamberSitePhase L k q
          (chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) αχ))
    let I : (σ → ℂ) → ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
      fun t ↦ chamberStepInteraction ρ μk L k N sc rfl cube q α αχ m Pol 𝓔
        (chamberPhotonField L k N rfl A) (Cf t)
    let Vp : (σ → ℂ) → ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
      fun t ↦ gaussianForm (Dop (Cf t) - Dop (Cf 0)) + I t -
        algebraMap ℂ _ (algebraMapInv (I t))
    let W : (σ → ℂ) → ℂ := fun t ↦ algebraMapInv (I t) +
      ∑' n, connectedTree (Dop (Cf 0))⁻¹ (e (n + 1)) (fun _ ↦ Vp t) / (n + 1)!
    ∀ t : σ → ℂ, treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
      (1 + √(bm⁻¹ + μm⁻¹)) (diamWeight ϑ₀ dJ) (Vp t) ≤ rbar →
      chamberTerminalDensity ρ μk L k N sc rfl cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A (Cf t) =
        Complex.exp (-(εv * (N : ℂ) ^ 3)) *
        ((Dop (Cf 0)).det / (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField (L ^ k * N) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * N) αχ))).det) *
        Complex.exp (∑ X ∈ Pol, 𝔓 X (Cf t) + W t) := by
  intro Cf Dop I Vp W t ht
  have hμk : 0 < μk := hμm0.trans_le hμm
  have hB : ∀ l, ((chamberPhotonField L k N rfl A + Cf 0 +
      chamberSeamField (L ^ k * N) αχ) l).im = 0 := by
    intro l
    simp [Cf, chamberPhotonField, chamberSeamField]
  have hDu : IsUnit (Dop (Cf 0)).det :=
    (isUnit_det_chamberOperators_of_im_eq_zero isHermitian_chamberGamma
      (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ0 L hL k hk rfl hμk
      q _ hB).2
  -- the covariance `D(𝒞(0))⁻¹` at the `U(1)` phases of the real background
  obtain ⟨r, hr⟩ := exists_eq_ofReal_of_im_eq_zero hB
  have hK6 : |(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3)| / 2 * (|ρ| + 1) ≤ 6 := by
    have hw3 : (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3) = 6 := rfl
    rw [hw3, abs_of_nonneg hρ0, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  have hcov := l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance (a := L ^ k)
    (N := N) isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ0 hK6 hbm0 hbm hμm0
    hμm hμe hϑ₀ hϑ₀θ (fun b ↦ Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b)))
    (chamberSitePhase L k q (chamberPhotonField L k N rfl A + Cf 0 +
      chamberSeamField (L ^ k * N) αχ)) (norm_chamberSitePhase_of_im_eq_zero L k q hB)
  have h1 : linkPhaseC q (chamberPhotonField L k N rfl A + Cf 0 +
      chamberSeamField (L ^ k * N) αχ) =
      fun b ↦ ((Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b)) : Circle) : ℂ) := by
    rw [hr, linkPhaseC_ofReal_eq_circle]
  have hDeq : Dop (Cf 0) = coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (EuclideanSpace.torusCoarse (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μk
      (fun b ↦ ((Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b)) : Circle) : ℂ))
      (chamberSitePhase L k q (chamberPhotonField L k N rfl A + Cf 0 +
        chamberSeamField (L ^ k * N) αχ)) := by
    have h2 := torusBlockIndex_siteCast_rfl_eq_torusCoarse (ι := Fin 3) (L ^ k) N
    simp only [Dop]
    rw [h1, h2]
  set αG : ℝ := 2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3
    with hαG
  have hα : 0 ≤ αG := by
    rw [hαG]
    have := hbm0
    have := hμm0
    positivity
  have hGn : ‖(Dop (Cf 0))⁻¹‖ ≤ √(bm⁻¹ + μm⁻¹) ^ 2 := by
    rw [hDeq]
    exact hcov.1
  have hrow : ∀ x, ∑ z, ‖(Dop (Cf 0))⁻¹ x z‖ * Real.exp (ϑ₀ * ZMod.torusSupDist x.1 z.1) ≤
      αG := by
    rw [hDeq]
    exact hcov.2.1
  have hcol : ∀ z, ∑ x, ‖(Dop (Cf 0))⁻¹ x z‖ * Real.exp (ϑ₀ * ZMod.torusSupDist x.1 z.1) ≤
      αG := by
    rw [hDeq]
    exact hcov.2.2
  have hE1 : ∀ x z : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2),
      1 ≤ Real.exp (ϑ₀ * ZMod.torusSupDist x.1 z.1) :=
    fun x z ↦ Real.one_le_exp (mul_nonneg hϑ₀ (Nat.cast_nonneg _))
  have H : berezinDensity (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberSeamField (L ^ k * N) αχ))
        (chamberSitePhase L k q (chamberSeamField (L ^ k * N) αχ))) (Dop (Cf t))
        (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X (Cf t))
        (⟨I t, chamberStepInteraction_mem_even ρ μk L k N sc rfl cube q α αχ m Pol h𝓔 _ (Cf t)⟩ :
          WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1) =
      Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X (Cf t)) *
        ((Dop (Cf 0)).det / (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField (L ^ k * N) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * N) αχ))).det) *
        Complex.exp (W t) :=
    berezinDensity_eq_exp_mul_exp_tsum_connectedTree_of_treeRootNorm _ (Dop (Cf t))
      (Dop (Cf 0)) hDu _
      ⟨I t, chamberStepInteraction_mem_even ρ μk L k N sc rfl cube q α αχ m Pol h𝓔 _ (Cf t)⟩ e
      (Real.sqrt_nonneg _) hα hGn _ hE1 hrow hcol (diamWeight ϑ₀ dJ) (one_le_diamWeight hϑ₀ dJ)
      ht hsmall
  rw [chamberTerminalDensity_eq_terminalDensityAt]
  refine H.trans ?_
  rw [Complex.exp_add (-(εv * (N : ℂ) ^ 3)) (∑ X ∈ Pol, 𝔓 X (Cf t)),
    Complex.exp_add (∑ X ∈ Pol, 𝔓 X (Cf t)) (W t)]
  ring

open Nat in
/-- WEAKER THAN THE PRINT, said first: as `chamberTerminalDensity_eq_mul_exp_add_treeLog` (one mark
at a time; the covariance at a lower bound).
**The terminal ratio is `e^{D + W - W(0)}` at one mark** (QED3.tex 31a47c5 prop:interacting-factor
l.18094–18107, the ratio `R_tm(t) = Y(𝒞(t))/Y(0)` of eq:interacting-terminal-ratio, with
l.18510–18513, l.18801 and the logarithm `𝒢(t) = ∑_X 𝔓_*(X, 𝒞(t)) + W(t) - W(0)` of
l.18991–18995): for the level-`k` density `y_k^x(A; C)` at every vacuum energy and mass, and every
mark `t` at which the first line of eq:interacting-differentiated-norms holds at `t` and at `0`,
with the tree smallness `α_G r̄ ≤ 1/2` and the vanishing `∑_X 𝔓(X, 𝒞(0)) = 0` (l.17963–17964; at
the stop `accumulatedDeterminant_flow_apply_zero`):
`y(𝒞(t)) = y(𝒞(0)) e^{∑_X 𝔓(X, 𝒞(t)) + W(t) - W(0)}`. This is the premise `S_hG` of the reference
frame for `G = D + W - W(0)` at one field. A REDUCTION to the first line at `t` and `0`. Proof:
`chamberTerminalDensity_eq_mul_exp_add_treeLog` at `t` and at `0`. -/
theorem chamberTerminalDensity_eq_mul_exp_add_treeLog_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (μk : ℝ) (L : ℕ) [NeZero L] (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) [NeZero N]
    [NeZero (L ^ k * N)] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite (L ^ k * N) → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ)
    (e : ∀ n : ℕ, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s) {bm μm ϑ₀ rbar : ℝ}
    (hbm0 : 0 < bm) (hbm : bm ≤ blockPenaltyCoeff L k) (hμm0 : 0 < μm) (hμm : μm ≤ μk)
    (hμe : μm ≤ 12 * Real.exp 1) (hϑ₀ : 0 ≤ ϑ₀) (hϑ₀θ : ϑ₀ ≤ μm / (12 * Real.exp 1) / 2)
    (dJ : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ)
    (hsmall : (2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3) * rbar ≤
      1 / 2) :
    let Cf : (σ → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ :=
      fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Dop : (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) →
        Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun C ↦ coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) αχ))
        (chamberSitePhase L k q
          (chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) αχ))
    let I : (σ → ℂ) → ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
      fun t ↦ chamberStepInteraction ρ μk L k N sc rfl cube q α αχ m Pol 𝓔
        (chamberPhotonField L k N rfl A) (Cf t)
    let Vp : (σ → ℂ) → ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
      fun t ↦ gaussianForm (Dop (Cf t) - Dop (Cf 0)) + I t -
        algebraMap ℂ _ (algebraMapInv (I t))
    let W : (σ → ℂ) → ℂ := fun t ↦ algebraMapInv (I t) +
      ∑' n, connectedTree (Dop (Cf 0))⁻¹ (e (n + 1)) (fun _ ↦ Vp t) / (n + 1)!
    ∀ t : σ → ℂ, treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
      (1 + √(bm⁻¹ + μm⁻¹)) (diamWeight ϑ₀ dJ) (Vp t) ≤ rbar →
      treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (1 + √(bm⁻¹ + μm⁻¹)) (diamWeight ϑ₀ dJ) (Vp 0) ≤ rbar →
      ∑ X ∈ Pol, 𝔓 X (Cf 0) = 0 →
      chamberTerminalDensity ρ μk L k N sc rfl cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A (Cf t) =
        chamberTerminalDensity ρ μk L k N sc rfl cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A (Cf 0) *
          Complex.exp (∑ X ∈ Pol, 𝔓 X (Cf t) + W t - W 0) := by
  intro Cf Dop I Vp W t ht h0 hD0
  have H : ∀ s : σ → ℂ, treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
      (1 + √(bm⁻¹ + μm⁻¹)) (diamWeight ϑ₀ dJ) (Vp s) ≤ rbar →
      chamberTerminalDensity ρ μk L k N sc rfl cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A (Cf s) =
        Complex.exp (-(εv * (N : ℂ) ^ 3)) *
        ((Dop (Cf 0)).det / (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField (L ^ k * N) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * N) αχ))).det) *
        Complex.exp (∑ X ∈ Pol, 𝔓 X (Cf s) + W s) :=
    chamberTerminalDensity_eq_mul_exp_add_treeLog hρ0 hρ1 μk L hL k hk N sc cube q α αχ εv m Pol 𝔓
      𝓔 h𝓔 A ĉ e hbm0 hbm hμm0 hμm hμe hϑ₀ hϑ₀θ dJ hsmall
  rw [H t ht, H 0 h0, hD0, zero_add, mul_assoc _ (Complex.exp (W 0)), ← Complex.exp_add]
  congr 2
  ring

open Nat in
/-- **Witness** for `chamberTerminalDensity_eq_mul_exp_add_treeLog` and
`chamberTerminalDensity_eq_mul_exp_add_treeLog_sub`: at every `0 ≤ ρ ≤ 1`, `μ_k > 0`, `L > 1`,
`k ≥ 1`, every real block field `A` (in particular a non-constant one), every copy family `ĉ`,
activity family `𝓔`, polymer function `𝔓`, vacuum energy `ε^v` and index distance `d_J`, at zero
mass and no polymers, the hypotheses of both statements hold together at `b₋ = 1 - L⁻¹`,
`μ₋ = min(μ_k, 1)`, `ϑ₀ = 0`, `r̄ = 0` and the mark `t = 0`, and the first statement then gives the
Gaussian factor `y(𝒞(0)) = e^{-ε^v N³} (det D(𝒞(0)) / det D_k(A_χ)) e^{W(0)}`. LIMIT, said: the mark
is `0` and there are no polymers (`V_+(0) = 0`); the first line at a nonzero mark is the frame's
`B_hQ` and line-1 inputs. -/
theorem chamberTerminalDensity_eq_mul_exp_add_treeLog_witness {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (μk : ℝ) (hμk : 0 < μk) (L : ℕ) [NeZero L] (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) [NeZero N]
    [NeZero (L ^ k * N)] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite (L ^ k * N) → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv : ℂ)
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ)
    (e : ∀ n : ℕ, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s)
    (dJ : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ) :
    let Cf : (σ → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ :=
      fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Dop : (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) →
        Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun C ↦ coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) αχ))
        (chamberSitePhase L k q
          (chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) αχ))
    let I : (σ → ℂ) → ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
      fun t ↦ chamberStepInteraction ρ μk L k N sc rfl cube q α αχ 0 ∅ 𝓔
        (chamberPhotonField L k N rfl A) (Cf t)
    let Vp : (σ → ℂ) → ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
      fun t ↦ gaussianForm (Dop (Cf t) - Dop (Cf 0)) + I t -
        algebraMap ℂ _ (algebraMapInv (I t))
    let W : (σ → ℂ) → ℂ := fun t ↦ algebraMapInv (I t) +
      ∑' n, connectedTree (Dop (Cf 0))⁻¹ (e (n + 1)) (fun _ ↦ Vp t) / (n + 1)!
    0 < 1 - (L : ℝ)⁻¹ ∧ 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff L k ∧ 0 < min μk 1 ∧
      min μk 1 ≤ μk ∧ min μk 1 ≤ 12 * Real.exp 1 ∧
      (0 : ℝ) ≤ min μk 1 / (12 * Real.exp 1) / 2 ∧
      (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * (min μk 1)⁻¹ *
        (24 / (min μk 1 / (12 * Real.exp 1))) ^ 3) * 0 ≤ 1 / 2 ∧
      treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + (min μk 1)⁻¹)) (diamWeight 0 dJ) (Vp 0) ≤ 0 ∧
      ∑ X ∈ (∅ : Finset (Finset Cb)), 𝔓 X (Cf 0) = 0 ∧
      chamberTerminalDensity ρ μk L k N sc rfl cube q α αχ εv 0 ∅ 𝔓 𝓔 h𝓔 A (Cf 0) =
        Complex.exp (-(εv * (N : ℂ) ^ 3)) *
        ((Dop (Cf 0)).det / (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField (L ^ k * N) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * N) αχ))).det) *
        Complex.exp (∑ X ∈ (∅ : Finset (Finset Cb)), 𝔓 X (Cf 0) + W 0) := by
  intro Cf Dop I Vp W
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  have hb0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL')
  have hb : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff L k := sub_le_blockPenaltyCoeff hL' hk
  have hm0 : 0 < min μk 1 := lt_min hμk one_pos
  have hme : min μk 1 ≤ 12 * Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith [min_le_right μk 1]
  have hθ : (0 : ℝ) ≤ min μk 1 / (12 * Real.exp 1) / 2 := by positivity
  have hs : (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * (min μk 1)⁻¹ *
      (24 / (min μk 1 / (12 * Real.exp 1))) ^ 3) * 0 ≤ 1 / 2 := by
    rw [mul_zero]
    norm_num
  have hI : I 0 = 0 := by
    simp only [I]
    rw [chamberStepInteraction_zero_eq_sum_map, Finset.sum_empty]
  have hV : Vp 0 = 0 := by
    simp only [Vp, hI, sub_self, gaussianForm_zero, map_zero, zero_add]
  have hT : treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
      (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + (min μk 1)⁻¹)) (diamWeight 0 dJ) (Vp 0) ≤ 0 := by
    rw [hV]
    simp [treeRootNorm]
  exact ⟨hb0, hb, hm0, min_le_left _ _, hme, hθ, hs, hT, Finset.sum_empty,
    chamberTerminalDensity_eq_mul_exp_add_treeLog hρ0 hρ1 μk L hL k hk N sc cube q α αχ εv 0 ∅ 𝔓
      𝓔 h𝓔 A ĉ e hb0 hb hm0 (min_le_left _ _) hme le_rfl hθ dJ hs 0 hT⟩

open Nat in
open scoped Matrix.Norms.L2Operator in
/-- WEAKER THAN THE PRINT, said first: as `chamberTerminalDensity_eq_mul_exp_add_treeLog` (one mark
at a time; the covariance at a lower bound).
**The size of the tree logarithm at one mark** (QED3.tex 31a47c5 prop:interacting-tree-log l.18801
with the convergence of the tree series under the tree smallness l.18521–18527): with `D`, `I`,
`V_+` and `W` as in `eq_add_treeLog_sub_of_chamberTerminalDensity`, at every mark `t` at which the
first line of eq:interacting-differentiated-norms holds, `ρ_G(V_+(t); w_δ) ≤ r̄`, with
`α_G r̄ ≤ 1/2`: `|W(t)| ≤ |V_0(t)| + 2 |X × 2| r̄` (`X` the coarse sites with their four spins). A
REDUCTION to that first line at `t`. DISCHARGED: the covariance bounds at `D(𝒞(0))⁻¹` (as in
`chamberTerminalDensity_eq_mul_exp_add_treeLog`); the series bound
`ExteriorAlgebra.norm_tsum_connectedTree_le_of_treeRootNorm`. Its hypotheses are those of
`chamberTerminalDensity_eq_mul_exp_add_treeLog` (witness `..._witness`). -/
theorem norm_treeLog_le_of_treeRootNorm {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (μk : ℝ) (L : ℕ) [NeZero L] (k : ℕ) (N : ℕ) [NeZero N]
    [NeZero (L ^ k * N)] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite (L ^ k * N) → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ)
    (e : ∀ n : ℕ, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s) {bm μm ϑ₀ rbar : ℝ}
    (hbm0 : 0 < bm) (hbm : bm ≤ blockPenaltyCoeff L k) (hμm0 : 0 < μm) (hμm : μm ≤ μk)
    (hμe : μm ≤ 12 * Real.exp 1) (hϑ₀ : 0 ≤ ϑ₀) (hϑ₀θ : ϑ₀ ≤ μm / (12 * Real.exp 1) / 2)
    (dJ : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ)
    (hsmall : (2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3) * rbar ≤
      1 / 2) :
    let Cf : (σ → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ :=
      fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Dop : (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) →
        Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun C ↦ coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) αχ))
        (chamberSitePhase L k q
          (chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) αχ))
    let I : (σ → ℂ) → ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
      fun t ↦ chamberStepInteraction ρ μk L k N sc rfl cube q α αχ m Pol 𝓔
        (chamberPhotonField L k N rfl A) (Cf t)
    let Vp : (σ → ℂ) → ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
      fun t ↦ gaussianForm (Dop (Cf t) - Dop (Cf 0)) + I t -
        algebraMap ℂ _ (algebraMapInv (I t))
    let W : (σ → ℂ) → ℂ := fun t ↦ algebraMapInv (I t) +
      ∑' n, connectedTree (Dop (Cf 0))⁻¹ (e (n + 1)) (fun _ ↦ Vp t) / (n + 1)!
    ∀ t : σ → ℂ, treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
      (1 + √(bm⁻¹ + μm⁻¹)) (diamWeight ϑ₀ dJ) (Vp t) ≤ rbar →
      ‖W t‖ ≤ ‖algebraMapInv (I t)‖ +
        2 * Fintype.card (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) * rbar := by
  intro Cf Dop I Vp W t ht
  have hμk : 0 < μk := hμm0.trans_le hμm
  have hB : ∀ l, ((chamberPhotonField L k N rfl A + Cf 0 +
      chamberSeamField (L ^ k * N) αχ) l).im = 0 := by
    intro l
    simp [Cf, chamberPhotonField, chamberSeamField]
  -- the covariance `D(𝒞(0))⁻¹` at the `U(1)` phases of the real background
  obtain ⟨r, hr⟩ := exists_eq_ofReal_of_im_eq_zero hB
  have hK6 : |(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3)| / 2 * (|ρ| + 1) ≤ 6 := by
    have hw3 : (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3) = 6 := rfl
    rw [hw3, abs_of_nonneg hρ0, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  have hcov := l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance (a := L ^ k)
    (N := N) isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ0 hK6 hbm0 hbm hμm0
    hμm hμe hϑ₀ hϑ₀θ (fun b ↦ Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b)))
    (chamberSitePhase L k q (chamberPhotonField L k N rfl A + Cf 0 +
      chamberSeamField (L ^ k * N) αχ)) (norm_chamberSitePhase_of_im_eq_zero L k q hB)
  have h1 : linkPhaseC q (chamberPhotonField L k N rfl A + Cf 0 +
      chamberSeamField (L ^ k * N) αχ) =
      fun b ↦ ((Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b)) : Circle) : ℂ) := by
    rw [hr, linkPhaseC_ofReal_eq_circle]
  have hDeq : Dop (Cf 0) = coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (EuclideanSpace.torusCoarse (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μk
      (fun b ↦ ((Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b)) : Circle) : ℂ))
      (chamberSitePhase L k q (chamberPhotonField L k N rfl A + Cf 0 +
        chamberSeamField (L ^ k * N) αχ)) := by
    have h2 := torusBlockIndex_siteCast_rfl_eq_torusCoarse (ι := Fin 3) (L ^ k) N
    simp only [Dop]
    rw [h1, h2]
  set αG : ℝ := 2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3
    with hαG
  have hα : 0 ≤ αG := by
    rw [hαG]
    have := hbm0
    have := hμm0
    positivity
  have hGn : ‖(Dop (Cf 0))⁻¹‖ ≤ √(bm⁻¹ + μm⁻¹) ^ 2 := by
    rw [hDeq]
    exact hcov.1
  have hrow : ∀ x, ∑ z, ‖(Dop (Cf 0))⁻¹ x z‖ * Real.exp (ϑ₀ * ZMod.torusSupDist x.1 z.1) ≤
      αG := by
    rw [hDeq]
    exact hcov.2.1
  have hcol : ∀ z, ∑ x, ‖(Dop (Cf 0))⁻¹ x z‖ * Real.exp (ϑ₀ * ZMod.torusSupDist x.1 z.1) ≤
      αG := by
    rw [hDeq]
    exact hcov.2.2
  have hE1 : ∀ x z : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2),
      1 ≤ Real.exp (ϑ₀ * ZMod.torusSupDist x.1 z.1) :=
    fun x z ↦ Real.one_le_exp (mul_nonneg hϑ₀ (Nat.cast_nonneg _))
  have hV0 : (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
      (Vp t) ∅ = 0 := by
    simp only [Vp]
    rw [repr_empty_eq_algebraMapInv, map_sub, map_add, algebraMapInv_gaussianForm, zero_add,
      algebraMap_leftInverse, sub_self]
  have H := norm_tsum_connectedTree_le_of_treeRootNorm (Dop (Cf 0))⁻¹ e (Vp t)
    (Real.sqrt_nonneg _) hα hGn _ hE1 hrow hcol (diamWeight ϑ₀ dJ) (one_le_diamWeight hϑ₀ dJ) hV0
    ht hsmall
  exact (norm_add_le _ _).trans (add_le_add_right H.2 _)

open Nat in
open scoped Matrix.Norms.L2Operator in
/-- The vacuum energy `ε^v` and the terminal mass `m` are binders: the native reference frame's
`Ystop` has `m_* = 0`, `ε^v = 0` (thm:rgfl-terminal-zero-pair l.13647–13651), the projected twin
has `|m_*| ≤ e_*^{3/4-8ε}/8` (eq:rgfl-reference-terminal-input l.13807–13812); the mass term
`-m ⟨ψ̄, ψ⟩` of `Z_in` (l.18046–18050) enters `I(t)`, hence `V_+` and `W`.
A REDUCTION, premises named first: on a preconnected set `U ∋ 0` of marks, the first line of
eq:interacting-differentiated-norms in the tree root norm, `ρ_G(V_+(t); w_δ) ≤ r̄` for `t ∈ U`
(QED3.tex 31a47c5 l.18534–18536, `h_G = 1 + g`, `g = (b₋⁻¹ + μ₋⁻¹)^{1/2}`, l.17783–17785, for any
index distance `d_J` in `w_δ`) with the tree smallness `α_G r̄ ≤ 1/2` (l.18521–18527,
`α_G = 2b₋⁻¹ + 4eμ₋⁻¹(24/θ_CT)³`, l.17790–17791); the vanishing `∑_X 𝔓(X, 0) = 0` (l.17963–17964;
at the stop `accumulatedDeterminant_flow_apply_zero`); the continuity on `U` of the polymer sum
`t ↦ ∑_X 𝔓(X, 𝒞(t))` (l.17963–17969; at the stop
`exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark` on a larger polydisc) and
of `W` (the analyticity clause of prop:interacting-tree-log, l.18800; the reference frame's premise
`hW`). The covariance bounds eq:interacting-Gaussian-covariance (l.17798–17804) at
`G = D_*(𝒜)⁻¹` and the invertibility of `D_*(𝒜)` and of the reference `D_*(A_χ)` are DISCHARGED
(`l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance`,
`isUnit_det_chamberOperators_of_im_eq_zero`, `isUnit_det_coarseOperatorC_chamberSeamField`), with
the print's data `1 < L`, `1 ≤ k`, `0 ≤ ρ ≤ 1`, `0 < b₋ ≤ b_k`, `0 < μ₋ ≤ μ_k`, `μ₋ ≤ 12e`,
`0 ≤ ϑ₀ ≤ θ_CT/2`.
**The tree representation of the normalized logarithm at the terminal density** (QED3.tex 31a47c5
l.18991–18995, with eq:interacting-real-Gaussian-factor l.18510–18513 and l.18801): for the
level-`k` density `y_k^x(A; C)` at every vacuum energy and mass, a real block field `A`, the
marked field `𝒞(t) = ∑_u t_u ĉ_u`, the coarse operator `D(C) = D_k(𝒜 + C + A_χ)` at the photon
field `𝒜 = chamberPhotonField A` (`η_k H_k^ph A`), the evaluated interaction `I(t)`, its scalar
part `V₀(t)`,
`V_+(t) = -⟨Ψ̄, (D(𝒞(t)) - D(𝒞(0))) Ψ⟩ + I(t) - V₀(t)` and
`W(t) = V₀(t) + ∑_{n ≥ 1} T_n(V_+(t), …, V_+(t)) / n!` at the covariance `D(𝒞(0))⁻¹`: every `G`
continuous on `U` with `G(0) = 0` and `y(𝒞(t)) = y(𝒞(0)) e^{G(t)}` on `U` is
`G(t) = ∑_X 𝔓(X, 𝒞(t)) + W(t) - W(0)` on `U`. At the reference frame's stop, on the fields
`x = (θ, A)` of `Ω_sf` with `dirMean A = 0` (where the frame gives the ratio identity of `G`), this
is its premise `hrep` at `P θ A`, with `U` the closed polydisc of radius `t_x/2` and the frame's
`W x` this `W`; at `dirMean A ≠ 0` it gives `hrep` only for a `G` with the ratio identity there. -/
theorem eq_add_treeLog_sub_of_chamberTerminalDensity {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (μk : ℝ) (L : ℕ) [NeZero L] (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) [NeZero N]
    [NeZero (L ^ k * N)] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite (L ^ k * N) → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ)
    (e : ∀ n : ℕ, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s) {bm μm ϑ₀ rbar : ℝ}
    (hbm0 : 0 < bm) (hbm : bm ≤ blockPenaltyCoeff L k) (hμm0 : 0 < μm) (hμm : μm ≤ μk)
    (hμe : μm ≤ 12 * Real.exp 1) (hϑ₀ : 0 ≤ ϑ₀) (hϑ₀θ : ϑ₀ ≤ μm / (12 * Real.exp 1) / 2)
    (dJ : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ)
    (hsmall : (2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3) * rbar ≤
      1 / 2)
    {U : Set (σ → ℂ)} (hU : IsPreconnected U) (h0 : (0 : σ → ℂ) ∈ U) :
    let Cf : (σ → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ :=
      fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Dop : (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) →
        Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun C ↦ coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) αχ))
        (chamberSitePhase L k q
          (chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) αχ))
    let I : (σ → ℂ) → ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
      fun t ↦ chamberStepInteraction ρ μk L k N sc rfl cube q α αχ m Pol 𝓔
        (chamberPhotonField L k N rfl A) (Cf t)
    let Vp : (σ → ℂ) → ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
      fun t ↦ gaussianForm (Dop (Cf t) - Dop (Cf 0)) + I t -
        algebraMap ℂ _ (algebraMapInv (I t))
    let W : (σ → ℂ) → ℂ := fun t ↦ algebraMapInv (I t) +
      ∑' n, connectedTree (Dop (Cf 0))⁻¹ (e (n + 1)) (fun _ ↦ Vp t) / (n + 1)!
    (∀ t ∈ U, treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
      (1 + √(bm⁻¹ + μm⁻¹)) (diamWeight ϑ₀ dJ) (Vp t) ≤ rbar) →
    ∑ X ∈ Pol, 𝔓 X (Cf 0) = 0 →
    ContinuousOn (fun t ↦ ∑ X ∈ Pol, 𝔓 X (Cf t)) U → ContinuousOn W U →
    ∀ G : (σ → ℂ) → ℂ, ContinuousOn G U → G 0 = 0 →
      (∀ t ∈ U, chamberTerminalDensity ρ μk L k N sc rfl cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A (Cf t) =
        chamberTerminalDensity ρ μk L k N sc rfl cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A (Cf 0) *
          Complex.exp (G t)) →
      ∀ t ∈ U, G t = ∑ X ∈ Pol, 𝔓 X (Cf t) + W t - W 0 := by
  intro Cf Dop I Vp W hρb hD0 hDc hWc G hGc hG0 hG
  have hμk : 0 < μk := hμm0.trans_le hμm
  have hB : ∀ l, ((chamberPhotonField L k N rfl A + Cf 0 +
      chamberSeamField (L ^ k * N) αχ) l).im = 0 := by
    intro l
    simp [Cf, chamberPhotonField, chamberSeamField]
  have hDu : IsUnit (Dop (Cf 0)).det :=
    (isUnit_det_chamberOperators_of_im_eq_zero isHermitian_chamberGamma
      (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ0 L hL k hk rfl hμk
      q _ hB).2
  have hD₀u := isUnit_det_coarseOperatorC_chamberSeamField isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ0 L hL k hk
    (T := L ^ k * N) (N' := N) rfl hμk q αχ
  -- the Gaussian factor and the tree logarithm at every mark of `U`
  -- (`chamberTerminalDensity_eq_mul_exp_add_treeLog`)
  have hfac : ∀ t ∈ U,
      chamberTerminalDensity ρ μk L k N sc rfl cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A (Cf t) =
        Complex.exp (-(εv * (N : ℂ) ^ 3)) *
        ((Dop (Cf 0)).det / (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField (L ^ k * N) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * N) αχ))).det) *
        Complex.exp (∑ X ∈ Pol, 𝔓 X (Cf t) + W t) :=
    fun t ht ↦ chamberTerminalDensity_eq_mul_exp_add_treeLog hρ0 hρ1 μk L hL k hk N sc cube q α
      αχ εv m Pol 𝔓 𝓔 h𝓔 A ĉ e hbm0 hbm hμm0 hμm hμe hϑ₀ hϑ₀θ dJ hsmall t (hρb t ht)
  exact eq_add_sub_of_eq_mul_exp_add hU h0
    (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero hDu.ne_zero hD₀u.ne_zero)) hfac hD0 hG
    hG0 hGc hDc hWc

/-- info: 'AbelianGauge.eq_add_treeLog_sub_of_chamberTerminalDensity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_add_treeLog_sub_of_chamberTerminalDensity

/-- info: 'AbelianGauge.coarseOperatorC_linkPhaseC_ofReal_eq_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coarseOperatorC_linkPhaseC_ofReal_eq_circle

/-- info: 'AbelianGauge.eq_add_sub_of_eq_mul_exp_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_add_sub_of_eq_mul_exp_add

/-- info: 'AbelianGauge.eq_add_sub_of_eq_mul_exp_add_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_add_sub_of_eq_mul_exp_add_witness

/-- info: 'AbelianGauge.chamberTerminalDensity_eq_mul_exp_add_treeLog' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chamberTerminalDensity_eq_mul_exp_add_treeLog

/-- info: 'AbelianGauge.chamberTerminalDensity_eq_mul_exp_add_treeLog_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chamberTerminalDensity_eq_mul_exp_add_treeLog_sub

/-- info: 'AbelianGauge.chamberTerminalDensity_eq_mul_exp_add_treeLog_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chamberTerminalDensity_eq_mul_exp_add_treeLog_witness

/-- info: 'AbelianGauge.norm_treeLog_le_of_treeRootNorm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_treeLog_le_of_treeRootNorm

end AbelianGauge
