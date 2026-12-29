/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFluctuationShiftHolomorphy

/-!
# The localized fluctuation activity on the connection-pair domain

The premise `hshift` of `AbelianGauge.differentiableOn_repr_chamberFiniteActivity` on
`R̃_k^- × 𝔛_k` (prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11589–11590: the coefficients of
`F(Y)` are "analytic in the connection variables"): the substitution
`ψ^# ↦ ψ^# + W_k^#(s'', B)`, `ψ̄^# ↦ ψ̄^# + W̄_k^#(s'', B)` (NLM1 §5.2, `W_k^# = H_k^# Γ̃_k`,
`B = 𝒜 + 𝒞`) has holomorphic coefficients in `ζ = (𝒜, 𝒞)`, the reference of the FBM1 bounds taken
at each point (as for the first families, `differentiableOn_repr_map_inr_weakenedFirstFamily`).

* `AbelianGauge.analyticOnNhd_weakenedCovariance_interior`: the frame-`τ` entries of the weakened
  coarse covariance `Γ(s'')` are analytic on the interior of the reference ball (the bound and the
  line-holomorphy clauses of `WeakenedCovarianceGaugeBounds`, Osgood).
* `AbelianGauge.differentiableOn_repr_fluctuationShift_weakenedFluctuationField`: the premise
  `hshift` on `R̃_k^- × 𝔛_k`, in any basis of the generators of the second localization.
* `AbelianGauge.differentiableOn_repr_chamberFiniteActivity_splitGaugeDomain`: the premise `hFd`
  of `isAnalyticOn_chamberFluctuationLogarithm` on `R̃_k^- × 𝔛_k` in any basis of the generators
  (the substitutions, the first families, the shifts and the local terms assembled by
  `differentiableOn_repr_chamberFiniteActivity`).

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  AffineSignedPerm

namespace AbelianGauge

open Metric Parametrix ChamberDirac Extraction

section Reference

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B B₁ Bc : Type*}
  [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (β : (Fin 3 → ZMod (n * Nc)) → B) (L : ℕ)
  [NeZero L] (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ)
  (A₀ : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ)
  (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod (n * Nc)) → ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (q a b' : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The frame-`τ` covariance entries are analytic on the interior of the reference ball** (the
covariance analogue of `analyticOnNhd_weakenedFamilies_interior`): at constants with
`WeakenedCovarianceGaugeBounds`, a real reference `A₀` within `θ₀` of the local gauges `dν_k` on
the links within `3 L ℓ₁` of the enlarged cubes and the smallness conditions at `θ₀`, `θ₁`, for
parameters `|σ''| ≤ r`, the entries of the weakened coarse covariance `Γ(σ'')` at the coarse phases
`1` and the frame `τ` are analytic on the interior of `{A' | ∀ l, |A' l - A₀ l| ≤ θ₁}` (bounded
there by the block majorant and holomorphic along complex lines inside it, Osgood's lemma
`analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul`). -/
theorem analyticOnNhd_weakenedCovariance_interior {b κ ϑ C CV CC : ℝ}
    (hcov : WeakenedCovarianceGaugeBounds γ w ρ B B₁ Bc L b κ ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁) (hNK : sc * K = n * Nc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ n * Nc) (hsc : 4 * (L * ℓ₁) < sc) {r : ℝ} (hr : 1 ≤ r)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (n * Nc)) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (n * Nc)) → Fin 3 → ZMod (n * Nc)} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (n * Nc)) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hA₀ : ∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2) (h2 : 2 * |q| * (Λ * θ₁) ≤ 1)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : B₁ → B₁ → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    (σ'' : (Fin 3 → ZMod K) → ℂ) (hσ : ∀ c, ‖σ'' c‖ ≤ r) (x y : B₁ × s) :
    AnalyticOnNhd ℂ (fun A' ↦ weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
      cubeNeighbours π 1 a b' c' (expLinkC q A') (expPhaseC q τ A') σ'' x y)
      (interior {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
        ∀ l, ‖A' l - A₀ l‖ ≤ θ₁}) := by
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  classical
  have hX' : ∀ k : Fin 3 → ZMod K, #(cubeNeighbours k) ≤ 27 := fun k ↦
    (card_cubeNeighbours_le k).trans (by simp)
  have hA₀β : ∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀ :=
    fun k x μ ⟨x', hx, hx'⟩ ↦ hA₀ k x μ ⟨x', (torusDist_le_of_block_eq hp hβ hx.symm).trans_eq
      (by push_cast; ring), hx'⟩
  have h21 : (2 + 1 : ℝ) = 3 := by norm_num
  have hspec := hcov (n * Nc) p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy
    hdi hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc (Fin 3 → ZMod K) cubeNeighbours 27 hX' r hr π
      hQPQ q τ
    ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀β h1 h2 e₀ hey hei (by rw [h21]; exact hvG)
    (by rw [h21]; exact hrq) dY D hd htri Rπ hπ
  have hlin : ∀ (x v : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) (U' : Set ℂ) l,
      DifferentiableOn ℂ (fun t : ℂ ↦ (x + t • v) l) U' := fun x v U' l ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((differentiable_id.mul_const _).const_add _).differentiableOn
  have hent : ∀ (Mx : Matrix (B₁ × s) (B₁ × s) ℂ) (x y : B₁ × s),
      ‖Mx x y‖ ≤ blockMajorant Prod.fst Prod.fst Mx x.1 y.1 := fun Mx x y ↦
    (Finset.single_le_sum (s := univ.filter fun b : B₁ × s ↦ b.1 = y.1) (f := fun b ↦ ‖Mx x b‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_filter.2 ⟨Finset.mem_univ y, rfl⟩)).trans
        (sum_norm_le_blockMajorant Prod.fst Prod.fst Mx (a := x) rfl y.1)
  exact analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul
    (fun A' hA' ↦ (hent _ x y).trans (hspec.1 A' hA' σ'' hσ x.1 y.1))
    fun x' v U' hU' hxU ↦ hspec.2 U' hU' _ (hlin x' v U') hxU σ'' x y

end Reference

section PairDomain

variable {M : ℕ} {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (β : (Fin 3 → ZMod (n * Nc)) → B) (L : ℕ)
  [NeZero L] (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (q a b' α : ℝ)

/-- **The premise `hshift` on `R̃_k^- × 𝔛_k`** (the fluctuation shifts are holomorphic in the
connection pair, prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11589–11590, reduced to
`WeakenedHolderGaugeBounds` and `WeakenedCovarianceGaugeBounds`; the source instance of the FBM1
bounds is owed, Divergences DEF-CHAMBER-HK-PHASE): at the data of
`differentiableOn_repr_map_inr_weakenedFirstFamily`, for every parameter `t` with coordinates `0`
or `1`, the coefficients of `ψ^# ↦ ψ^# + W_k^#(t, 𝒜 + 𝒞)`, `ψ̄^# ↦ ψ̄^# + W̄_k^#(t, 𝒜 + 𝒞)` on the
basis monomials of any basis `bF` of the generators are holomorphic in `ζ = (𝒜, 𝒞)` on
`R̃_k^- × 𝔛_k`. Near `ζ₀` the cell connection of `𝒜 + 𝒞` stays in the interior of the reference
ball of `ζ₀` (`exists_firstFamilies_reference`, `mem_interior_of_isLocallyRegular`), where the
frame-`τ` entries of `H(t)`, `H_{-q}(t)` and `Γ(t)` are analytic
(`analyticOnNhd_weakenedFamilies_interior`, `analyticOnNhd_weakenedCovariance_interior`). -/
theorem differentiableOn_repr_fluctuationShift_weakenedFluctuationField
    [LinearOrder (FirstLeg (n * Nc) sc s B₁)] [LinearOrder (B₁ × s)] {b κ ϑ C CV CC : ℝ}
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC)
    (hcov : WeakenedCovarianceGaugeBounds γ w ρ B B₁ Bc L b κ ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * n) β) (hβ₁t : IsTorusBlocks n β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / n * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / n ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / n * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / n ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / n) (hNK : sc * K = n * Nc)
    (hdvd : L * n ∣ sc) (hodd : Odd (sc / (L * n)))
    (hN3 : 3 * sc + L * n ≤ n * Nc) (hsc : 4 * (L * n) < sc) {r : ℝ} (hr : 1 ≤ r)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (n * Nc)) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (n * Nc)) → Fin 3 → ZMod (n * Nc)} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (n * Nc)) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1)) {e ε R θ θ₀ θ₁ : ℝ}
    (hθ₀n : e ^ (-3 / 4 + ε) ≤ θ₀ * n)
    (hθ₁n : e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ * n)
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((n + Λ) * θ₀)) * C ≤ 1 / 2) (h2 : 2 * |q| * (Λ * θ₁) ≤ 1)
    (hvG : 2 * (Real.exp (ϑ / n) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * n)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / n) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * n) ≤ 1 / 2)
    {dY : B₁ → B₁ → ℝ} {D : ℝ}
    (hd : ∀ x x', (n : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    (he : 0 < e)
    (hr₁ : 1 < contourRadius₁ e ε) (hθ : 0 ≤ θ) (hM : 0 < M)
    (hR : (3 * sc / 2 + 3 * (L * n) + n + 1) / n ≤ R) (V V' : Matrix s s ℂ)
    {I : Type*} [Finite I] [LinearOrder I]
    (bF : Module.Basis I ℂ (((B₁ × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)))
    (t : (Fin 3 → ZMod K) → ℂ) (ht : ∀ c, t c = 0 ∨ t c = 1) (T S : Finset I) :
    DifferentiableOn ℂ (fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦ bF.ExteriorAlgebra.repr
      ((fluctuationShift (pairMap
        (weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α n
          c' (ζ.1 + ζ.2) t)
        (barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α
          n V V' (ζ.1 + ζ.2) t))).toLinearMap (bF.ExteriorAlgebra T)) S)
      (splitGaugeDomain n Nc M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
        ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hθ₀ : 0 ≤ θ₀ := le_of_mul_le_mul_right
    (show (0 : ℝ) * n ≤ θ₀ * n by rw [zero_mul]; exact (Real.rpow_pos_of_pos he _).le.trans hθ₀n)
    hn
  have hσ : ∀ c, ‖t c‖ ≤ r := fun c ↦ by
    rcases ht c with h | h <;> rw [h]
    · simpa using zero_le_one.trans hr
    · simpa using hr
  intro ζ₀ hζ₀
  refine (exists_firstFamilies_reference (K := K) (L := L) he
    (isSplitGaugeRegular_of_mem_splitGaugeDomain hζ₀.1) hM hNK hR p hp).elim
      fun A₀ h ↦ h.elim fun ν h ↦ h.elim fun θ₀' h ↦ h.elim fun θ₁' h ↦ ?_
  have hθ₀le : θ₀' ≤ θ₀ := le_of_mul_le_mul_right (h.2.2.1.trans hθ₀n) hn
  have hθ₁le : θ₁' ≤ θ₁ := le_of_mul_le_mul_right (h.2.2.2.1.trans hθ₁n) hn
  have hAn := analyticOnNhd_weakenedFamilies_interior γ w ρ p β L β₁ m A₀ ν Γ τ π q a b' α n
    (hbd := hbd) (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ) (hΓΓ := hΓΓ)
    (hb' := hb') (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi := hdi) (hfi := hfi)
    (hci := hci) (hm0 := hm0) (hm1 := hm1) (hNK := hNK) (hdvd := hdvd) (hodd := hodd)
    (hN3 := hN3) (hsc := hsc) (hr := hr) (hQPQ := hQPQ) (hΛ := hΛ) (hctr := hctr) (hτd := hτd)
    (hτr := hτr) (hτb := hτb) (hθ₀ := hθ₀) (hA₀ := fun k x μ hx ↦ (h.2.1 k x μ hx).trans hθ₀le)
    (hey := hey) (hei := hei) (h1 := h1) (h2 := h2) (hvG := hvG) (hrq := hrq) (hd := hd)
    (htri := htri) (hπ := hπ) (σ'' := t) (hσ := hσ)
  have hAc := analyticOnNhd_weakenedCovariance_interior γ w ρ p β L β₁ m A₀ ν Γ τ π q a b' n
    (hcov := hcov) (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ) (hΓΓ := hΓΓ)
    (hb' := hb') (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi := hdi) (hfi := hfi)
    (hci := hci) (hm0 := hm0) (hm1 := hm1) (hNK := hNK) (hdvd := hdvd) (hodd := hodd)
    (hN3 := hN3) (hsc := hsc) (hr := hr) (hQPQ := hQPQ) (hΛ := hΛ) (hctr := hctr) (hτd := hτd)
    (hτr := hτr) (hτb := hτb) (hθ₀ := hθ₀) (hA₀ := fun k x μ hx ↦ (h.2.1 k x μ hx).trans hθ₀le)
    (hey := hey) (hei := hei) (h1 := h1) (h2 := h2) (hvG := hvG) (hrq := hrq) (hd := hd)
    (htri := htri) (hπ := hπ) (σ'' := t) (hσ := hσ)
  have he2 : 0 < e ^ (-ε / 2) / 2 := div_pos (Real.rpow_pos_of_pos he _) two_pos
  have hW0 := LatticeGauge.Abelian.mem_interior_of_isLocallyRegular
    (A₀ := fun c ↦ (A₀ c : ℂ)) hr₁
    (fun Z hZ' t' ht' c ↦
      (h.2.2.2.2 (isDifferenceBounded_of_mem_differenceDomain hζ₀.2) hZ' t' ht' c).trans hθ₁le)
    (isLocallyRegular_zero he2.le he2.le he2.le) hθ he2 he2 he2
  rw [add_zero] at hW0
  have hc₀ : Continuous fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦
        fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c) :=
    continuous_pi fun c ↦ (continuous_apply _).comp (continuous_fst.add continuous_snd)
  have hΩ := (isOpen_interior (s := {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
      ∀ l, ‖A' l - A₀ l‖ ≤ θ₁})).preimage hc₀
  have hD := differentiableOn_repr_fluctuationShift_weakenedFluctuationField_of_analyticOnNhd γ w
    ρ p L β₁ m Γ τ π q a b' α n τf τc hp hfr t c' V V' hAn.2.1 hAn.2.2 hAc bF
    (Ω := (fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦
        fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) ⁻¹'
      interior {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
        ∀ l, ‖A' l - A₀ l‖ ≤ θ₁}) (fun ζ hζ ↦ hζ) T S
  exact (hD.differentiableAt (hΩ.mem_nhds hW0)).differentiableWithinAt

end PairDomain

section FiniteActivityDomain

variable {M : ℕ} {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  {B Bc : Type*} [DecidableEq B] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N'))) (β : (Fin 3 → ZMod (L ^ k * N')) → B)
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc) (q a b' α : ℝ)

/-- **The localized fluctuation activity is holomorphic on `R̃_k^- × 𝔛_k`** (the premise `hFd` of
`isAnalyticOn_chamberFluctuationLogarithm` at the chamber objects, in any basis `bF` of the
generators; prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11589–11590, "analytic in the
connection variables", reduced to `WeakenedHolderGaugeBounds` and `WeakenedCovarianceGaugeBounds`,
NOT the source statement: the source instance of the FBM1 bounds is owed, Divergences
DEF-CHAMBER-HK-PHASE): at the data of `differentiableOn_repr_map_inr_weakenedFirstFamily` with
`ℓ₁ = n = L^k`, every coefficient of `F(Y)` is holomorphic in `ζ = (𝒜, 𝒞)` on `R̃_k^- × 𝔛_k`.
The substitutions are entire (`differentiableOn_repr_chamberSubstitution`), the first families and
the fluctuation shifts are holomorphic there (`differentiableOn_repr_map_inr_weakenedFirstFamily`,
`differentiableOn_repr_fluctuationShift_weakenedFluctuationField`), and `R̃_k^- × 𝔛_k` lies in
the connection domain `R̃_k × 𝔛_k` where `E` is analytic (`contourDomain_mem` at `t = 0`). -/
theorem differentiableOn_repr_chamberFiniteActivity_splitGaugeDomain
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))]
    [LinearOrder ((Fin 3 → ZMod N') × s)] [NeZero K'] {b κ ϑ C CV CC : ℝ}
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B (Fin 3 → ZMod N') Bc L b κ α ϑ C CV CC)
    (hcov : WeakenedCovarianceGaugeBounds γ w ρ B (Fin 3 → ZMod N') Bc L b κ ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * L ^ k) β) (hβ₁t : IsTorusBlocks (L ^ k) β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ((L ^ k : ℕ) : ℝ) * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ((L ^ k : ℕ) : ℝ) ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ((L ^ k : ℕ) : ℝ) * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ((L ^ k : ℕ) : ℝ) ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ((L ^ k : ℕ) : ℝ))
    (hNK : sc * K = L ^ k * N')
    (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k)))
    (hN3 : 3 * sc + L * L ^ k ≤ L ^ k * N') (hsc : 4 * (L * L ^ k) < sc) {r : ℝ} (hr : 1 ≤ r)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ β₁ v.1)
        ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * N')) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod (L ^ k * N')} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (L ^ k * N')) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ] ((Fin 3 → ZMod N') → ℂ))
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1)) {e ε R θ θ₀ θ₁ : ℝ}
    (hθ₀n : e ^ (-3 / 4 + ε) ≤ θ₀ * ((L ^ k : ℕ) : ℝ))
    (hθ₁n : e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ * ((L ^ k : ℕ) : ℝ))
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((((L ^ k : ℕ) : ℝ) + Λ) * θ₀)) * C ≤ 1 / 2) (h2 : 2 * |q| * (Λ * θ₁) ≤ 1)
    (hvG : 2 * (Real.exp (ϑ / ((L ^ k : ℕ) : ℝ)) * (2 * |q| * θ₁ * (Fintype.card s *
        (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) *
        (2 * (C * ((L ^ k : ℕ) : ℝ))) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ((L ^ k : ℕ) : ℝ)) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ((L ^ k : ℕ) : ℝ)) ≤
        1 / 2)
    {dY : (Fin 3 → ZMod N') → (Fin 3 → ZMod N') → ℝ} {D : ℝ}
    (hd : ∀ x x', ((L ^ k : ℕ) : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    (hr₁ : 1 < contourRadius₁ e ε) (hθ : 0 ≤ θ) (hM : 0 < M)
    (hR : (3 * sc / 2 + 3 * (L * ((L ^ k : ℕ) : ℝ)) + ((L ^ k : ℕ) : ℝ) + 1) / ((L ^ k : ℕ) : ℝ) ≤
      R) (V V' : Matrix s s ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (hZr : ∀ σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ, (∀ j, σ' j = 0 ∨ σ' j = 1) →
      IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (Zf σ'))
    {UE : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) (L ^ k) N' M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ UE)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hE : IsAnalyticOn UE E)
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    {I : Type*} [Finite I] [LinearOrder I]
    (bF : Module.Basis I ℂ ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (bT μT hT ν' : ℝ) (m' : ℂ)
    (Y : Finset (Fin 3 → ZMod K)) (S : Finset I) :
    DifferentiableOn ℂ (fun ζ ↦ bF.ExteriorAlgebra.repr
      (chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α (L ^ k) c' V V' bT μT
        hT ν' m' E y 𝒳 Zf ζ Y) S)
      (splitGaugeDomain (L ^ k) N' M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
        ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) := by
  have he2 : 0 < e ^ (-ε / 2) / 2 := div_pos (Real.rpow_pos_of_pos he _) two_pos
  have hEU : IsAnalyticOn (splitGaugeDomain (L ^ k) N' M R θ
      ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
      ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
      differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E := fun X S' ↦
    (hE X S').mono fun ζ hζ ↦ by
      have h0 := (contourDomain_mem (t := 0) he he1 hε hcharge hζ.1 hζ.2
        (isLocallyRegular_zero he2.le he2.le he2.le)
        (by rw [norm_zero]; exact zero_le_one.trans hr₁.le)).1
      rw [zero_smul, add_zero] at h0
      exact hdomU h0
  exact differentiableOn_repr_chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
    (L ^ k) bF c' V V' bT μT hT ν' m' E y 𝒳 Zf
    (fun Y'' T S' ↦ differentiableOn_repr_chamberSubstitution γ w ρ p q bF V V' bT μT hT _ Y'' T
      S')
    (fun i X _ t ht S' ↦ differentiableOn_repr_map_inr_weakenedFirstFamily γ w ρ p β L β₁ m Γ τ π
      q a b' α hbd hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc' hdy hfy hcy hdi hfi hci hm0 hm1 hNK hdvd hodd
      hN3 hsc hr hQPQ hΛ hctr hτd hτr hτb τf τc hfr hθ₀n hθ₁n hey hei h1 h2 hvG hrq hd htri hπ he
      he1 hε hcharge hr₁ hθ hM hR V V' Zf hZr hdomU hE y bF i X t ht S')
    (fun t ht T S' ↦ differentiableOn_repr_fluctuationShift_weakenedFluctuationField γ w ρ p β L β₁
      m Γ τ π q a b' α hbd hcov hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc' hdy hfy hcy hdi hfi hci hm0 hm1 hNK
      hdvd hodd hN3 hsc hr hQPQ hΛ hctr hτd hτr hτb τf τc hfr hθ₀n hθ₁n hey hei h1 h2 hvG hrq hd
      htri hπ he hr₁ hθ hM hR V V' bF t ht T S')
    hEU Y S

end FiniteActivityDomain

end AbelianGauge
