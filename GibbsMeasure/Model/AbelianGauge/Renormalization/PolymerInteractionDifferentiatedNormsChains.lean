/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionDifferentiatedNormsMixed
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionEntrySums

/-!
# The differentiated tree norms with the bound of `K₄` and the coarse entry sums discharged

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms (l.18551-18761).

* `AbelianGauge.treeNorms_polymerInteraction_le_of_coarseChains`: the three lines of
  eq:interacting-differentiated-norms with the bound of `K₄` (l.18717-18756) and the weighted
  entry sums of `∂_c K` and `∂_c ∂_{c'} K` (l.18633-18639, l.18703-18708) discharged from the
  chain majorants of the legs and of the coarse operator, a REDUCTION alongside
  `treeNorms_polymerInteraction_le_of_mixedSplit`.
-/

@[expose] public section

noncomputable section

open Function Filter Topology Metric Finset Module ExteriorAlgebra

namespace AbelianGauge

variable {M I N J : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  [AddCommGroup N] [Module ℂ N] [Fintype J] [LinearOrder J]

/-- **The three lines of eq:interacting-differentiated-norms with the bound of `K₄` and the
coarse entry sums discharged, a REDUCTION** (QED3.tex 31a47c5
prop:interacting-differentiated-norms, l.18519-18549; proof l.18551-18761), alongside
`treeNorms_polymerInteraction_le_of_mixedSplit`. WEAKER THAN THE PRINT: one mark `t` with
`|t_c|, |t_{c'}| ≤ t_x/2` and `|t|_∞ ≤ t_x`, marks `c ≠ c'` (the print: `|t|_∞ ≤ t_x/2`,
l.18546-18547); `h_L ≥ 1`; the derivatives are coefficientwise data, the `t_c`-derivative
`DE X z` given on the closed disc `|z - t_{c'}| ≤ t_x/2` with coefficients holomorphic there; the
degree count of `K₄` is made per placement (l.18749-18750). PREMISES THAT REMAIN, named first:
the premises of `treeNorms_polymerInteraction_le_of_mixedSplit` other than `hDE`, `hA₁N`,
`hA₁ρ`, `hA₂`, `hK₄`; the data of the second mark: `P_{c'}⁺` with `|P_{c'}⁺| ≤ p_β`,
`ε_{c'} ≤ q_x`, the chain majorants of eq:interacting-leg-first at `c'` and of
eq:interacting-leg-mixed (l.17494-17503) at `E = e^{-γ d}`, `d₀ = d(P_c⁺, P_{c'}⁺)`,
`d₁ = d(X⁺, P_c⁺)`, `d₂ = d(X⁺, P_{c'}⁺)` through their comparisons with the chain points, with
nearest sites and with the triangle inequality through `X⁺`, and `d₀ ≥ d_sep - 2M - 2`
(l.18698-18702); the locality of `∂_{c'} E^a` and of `∂_c ∂_{c'} E^a` (l.18721-18723);
eq:interacting-rooted-polymer-sum at the rate `γ/4` at the sites of `P_c⁺` and of `P_{c'}⁺`
(l.18594-18596); `∂_c ∂_{c'} V₀ = ∑_X (∂_c ∂_{c'} E^a(X))_∅` (l.18750-18752); the marked sets
`P_c`, `P_{c'}` with `|P_c| ≤ p_β` and `d(z, z') ≥ d_sep` on `P_c × P_{c'}` (l.18529); the row
and column majorants of the entries of `∂_c K` by the chains of eq:interacting-coarse-first
through `P_c` (l.17472-17474) with a constant `C₁` and `C₁ s_F² ≤ C_K` (l.17441:
`C₁ = 226 (C^F)²`), and the row majorant of the entries of `∂_c ∂_{c'} K` by
eq:interacting-coarse-mixed (l.17481-17488), at `E = e^{-γ d}` (the entries of the coarse kernel
as those of the coarse operator, stated on the entries); at most four coarse generators at a
site (not met at the print's frame, where a site carries eight generators, four components of
`Ψ` and of `Ψ̄`, l.17303: see `treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport`);
`d(j, P_c)` a function of the site of `j`, at most `d(y, z)` for `z ∈ P_c`; `d` symmetric.
DISCHARGED: `hK₄` (`treeSumNorm_mixedPlacements_add_norm_le`), `hA₁N` and `hA₁ρ`
(`sum_sum_norm_mul_setDistWeight_le_of_chain` at `∂_c K(t)`), `hA₂`
(`sum_sum_norm_le_of_mixedChain`), the neighbourhood form `hDE` from the closed disc, and
`s_F ≥ 1` from `s_F = (24/γ)³`, `γ ≤ 1`. CONCLUSION: the three lines (l.18534-18545) at `t`, with
`∂_c V₊(t) = DV(t_{c'})`. -/
theorem treeNorms_polymerInteraction_le_of_coarseChains {P C Z : Type*} [Finite C]
    [DecidableEq C] [Fintype Z] [DecidableEq Z]
    (b : Basis I ℂ M) (b' : Basis J ℂ N) (F : (C → ℂ) → M →ₗ[ℂ] N)
    (g : ℂ → M →ₗ[ℂ] N) (g' G' : M →ₗ[ℂ] N)
    (𝒳 𝒳c 𝒳c' : Finset P)
    (E : P → (C → ℂ) → ExteriorAlgebra ℂ M) (DE : P → ℂ → ExteriorAlgebra ℂ M)
    (DE' DDE : P → ExteriorAlgebra ℂ M)
    (K : (C → ℂ) → J → J → ℂ) (supp : P → Finset I) (d : J → J → ℕ) (eX : P → J → ℕ)
    (DX dM dXP : P → ℝ) (dP : J → ℕ) (Pc Pc' : Finset Z) (dZ : Z → P → ℝ)
    (π' : J → Z) (pos : I → Fin 2 → Z) (dY : Z → Z → ℝ) (A₁ : ℂ → J → J → ℂ) (A₂ : J → J → ℂ)
    (DV : ℂ → ExteriorAlgebra ℂ N) (DDV : ExteriorAlgebra ℂ N)
    (DDV₀ : ℂ) (Qc Qc' : Finset Z) (dPs : Z → ℕ) (d₁ d₂ : P → ℝ) (d₀ : ℝ)
    {hL hG ϑ γ κ Kpol CK eS ε M₀ αG CH sF CV qx εc εc' C₁ pβ dsep tx : ℝ} {t : C → ℂ}
    (c c' : C) (hcc : c ≠ c') (_hsmall₁ : 5 * hL * hG ≤ eS ^ (-1 / 4 + ε))
    (_hsmall₂ : (4 + M₀ ^ 3 / 2) * eS ^ ε ≤ 1)
    (_hsmall₃ : αG * (4 * hG ^ 2 * CK * eS ^ (2 * ε) + 650 * Kpol * eS ^ (1 / 4 - 7 * ε)) ≤
      1 / 2)
    (hsep : 6 * M₀ + 8 ≤ dsep) (hsF : sF = (24 / γ) ^ 3)
    (hCV : CV = 10 ^ 3 * CH ^ 2 * sF ^ 4 * Kpol)
    (hhL : 1 ≤ hL) (hhG : 1 ≤ hG) (hϑ : 0 ≤ ϑ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hKpol : 1 ≤ Kpol)
    (heS : 0 < eS) (hM : 0 ≤ M₀) (hϑγ : ϑ ≤ γ / 8) (hϑM : ϑ * M₀ ≤ 1)
    (htx : 0 < tx) (hqx : qx = 2 / tx)
    (hεc0 : 0 ≤ εc) (hpβ : 0 ≤ pβ) (hCK0 : 0 ≤ CK)
    (hEan : ∀ X ∈ 𝒳, ∀ S, DifferentiableOn ℂ (fun u ↦ b.ExteriorAlgebra.repr (E X u) S)
      (Set.univ.pi fun _ ↦ closedBall 0 tx))
    (hE : ∀ X ∈ 𝒳, ∀ u ∈ Set.univ.pi (fun _ : C ↦ closedBall (0 : ℂ) tx),
      weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (E X u) ≤
        eS ^ (1 / 4 - 7 * ε) * Real.exp (-(κ * dM X)))
    (htc : ‖t c‖ ≤ tx / 2) (ht : ∀ c', ‖t c'‖ ≤ tx)
    (hsupp : ∀ X ∈ 𝒳, ∀ s, b.ExteriorAlgebra.repr (E X t) s ≠ 0 → s ⊆ supp X)
    (hleg : ∀ X ∈ 𝒳, ∀ i ∈ supp X,
      ∑ j, ‖b'.repr (F t (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ hL)
    (hfix : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ j,
      ‖b'.repr (F t (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ Real.exp (-(γ / 4 * eX X j)) * hL)
    (hd0 : ∀ j, d j j = 0) (hd : ∀ X ∈ 𝒳, ∀ i j, (d i j : ℝ) ≤ eX X i + DX X + eX X j)
    (hDX : ∀ X ∈ 𝒳, 0 ≤ DX X) (hdiam : ∀ X ∈ 𝒳, ϑ * DX X ≤ dM X + 3)
    (hpol : ∀ j, ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * eX X j)) * Real.exp (-((κ - 1) * dM X)) ≤
      32 * Kpol)
    (hQ : treeRootNorm b' hG (diamWeight ϑ d)
      (∑ j, ∑ j', K t j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) ≤ 4 * hG ^ 2 * CK * eS ^ (2 * ε))
    (h𝒳c : 𝒳c ⊆ 𝒳) (hloc : ∀ X ∈ 𝒳, X ∉ 𝒳c → DE X (t c') = 0)
    (hsuppD : ∀ X ∈ 𝒳c, ∀ s, b.ExteriorAlgebra.repr (DE X (t c')) s ≠ 0 → s ⊆ supp X)
    (hmeet : ∀ X ∈ 𝒳c, ∀ j, (dP j : ℝ) ≤ DX X + eX X j)
    (hcount : ∑ X ∈ 𝒳c, Real.exp (-((κ - 1) * dM X)) ≤ Kpol * pβ)
    (hK : ∀ᶠ w in 𝓝 (t c'), ∀ j j',
      HasDerivAt (fun z ↦ K (update (update t c' w) c z) j j') (A₁ w j j') (t c))
    (hF : ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt
      (fun z ↦ b'.repr (F (update (update t c' w) c z) (b i)) j) (b'.repr (g w (b i)) j) (t c))
    (hDV : ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt (fun z ↦ b'.ExteriorAlgebra.repr
        (-(∑ j, ∑ j', K (update (update t c' w) c z) j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
          ∑ X ∈ 𝒳, ExteriorAlgebra.map (F (update (update t c' w) c z))
            (E X (update (update t c' w) c z)) -
          algebraMap ℂ (ExteriorAlgebra ℂ N)
            (∑ X ∈ 𝒳, algebraMapInv (E X (update (update t c' w) c z)))) S)
      (b'.ExteriorAlgebra.repr (DV w) S) (t c))
    (hdY0 : ∀ x y, 0 ≤ dY x y) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z)
    (hsumY : ∀ x, ∑ y, Real.exp (-(γ / 2 * dY x y)) ≤ sF)
    (hmaj : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ y',
      ∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖b'.repr (g (t c') (b i)) j‖ ≤
        CH * εc * ∑ k, ∑ z ∈ Pc, Real.exp (-(γ * dY (pos i k) z)) * Real.exp (-(γ * dY z y')))
    (heX : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k j, (eX X j : ℝ) ≤ dY (pos i k) (π' j))
    (hXP : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k, ∀ z ∈ Pc, dXP X ≤ dY (pos i k) z + (M₀ + 1))
    (hdZ : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k, ∀ z ∈ Pc, dZ z X ≤ dY (pos i k) z)
    (hcmp : ∀ X ∈ 𝒳, ∀ j, (dP j : ℝ) ≤ DX X + dXP X + eX X j)
    (hdXP : ∀ X ∈ 𝒳, 0 ≤ dXP X)
    (hpolD : ∀ z ∈ Pc, ∑ X ∈ 𝒳, Real.exp (-(γ / 2 * dZ z X)) * Real.exp (-((κ - 1) * dM X)) ≤
      32 * Kpol)
    (hPc : (Pc.card : ℝ) ≤ pβ)
    (hεc : εc ≤ qx) (hwE : eS ^ (1 / 4 - 7 * ε) ≤ 1 / 8) (hCK : CK ≤ CH * sF ^ 2)
    (hCH : 2 ≤ CH)
    (hdA₁ : ∀ j j', HasDerivAt (fun w ↦ A₁ w j j') (A₂ j j') (t c'))
    (hF' : ∀ i j, HasDerivAt (fun w ↦ b'.repr (F (update t c' w) (b i)) j)
      (b'.repr (g' (b i)) j) (t c'))
    (hG' : ∀ i j, HasDerivAt (fun w ↦ b'.repr (g w (b i)) j) (b'.repr (G' (b i)) j) (t c'))
    (hDE' : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (E X (update t c' w)) S)
      (b.ExteriorAlgebra.repr (DE' X) S) (t c'))
    (hDDE : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (DE X w) S)
      (b.ExteriorAlgebra.repr (DDE X) S) (t c'))
    (hdDV : ∀ S, HasDerivAt (fun w ↦ b'.ExteriorAlgebra.repr (DV w) S)
      (b'.ExteriorAlgebra.repr DDV S) (t c'))
    (htc' : ‖t c'‖ ≤ tx / 2) (hεc'0 : 0 ≤ εc') (hεc' : εc' ≤ qx)
    (hloc' : ∀ X ∈ 𝒳, X ∉ 𝒳c' → DE' X = 0)
    (hsuppD' : ∀ X ∈ 𝒳c', ∀ s, b.ExteriorAlgebra.repr (DE' X) s ≠ 0 → s ⊆ supp X)
    (hlocDD : ∀ X ∈ 𝒳, X ∉ 𝒳c ∨ X ∉ 𝒳c' → DDE X = 0)
    (hsuppDD : ∀ X ∈ 𝒳c, ∀ s, b.ExteriorAlgebra.repr (DDE X) s ≠ 0 → s ⊆ supp X)
    (h𝒳c₁ : ∀ X ∈ 𝒳c, d₁ X = 0) (h𝒳c'₂ : ∀ X ∈ 𝒳c', d₂ X = 0)
    (hDEb : ∀ z ∈ closedBall (t c') (tx / 2), ∀ X ∈ 𝒳, ∀ S, HasDerivAt
      (fun w ↦ b.ExteriorAlgebra.repr (E X (update (update t c' z) c w)) S)
      (b.ExteriorAlgebra.repr (DE X z) S) (t c))
    (hDEd : ∀ X ∈ 𝒳, ∀ S, DifferentiableOn ℂ (fun z ↦ b.ExteriorAlgebra.repr (DE X z) S)
      (closedBall (t c') (tx / 2)))
    (hmaj' : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ y',
      ∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖b'.repr (g' (b i)) j‖ ≤
        CH * εc' * ∑ k, ∑ z ∈ Pc',
          Real.exp (-(γ * dY (pos i k) z)) * Real.exp (-(γ * dY z y')))
    (hmajM : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ y',
      ∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖b'.repr (G' (b i)) j‖ ≤
        CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pc, ∑ z' ∈ Pc',
          (Real.exp (-(γ * dY (pos i k) z)) * Real.exp (-(γ * dY z z')) *
              Real.exp (-(γ * dY z' y')) +
            Real.exp (-(γ * dY (pos i k) z')) * Real.exp (-(γ * dY z' z)) *
              Real.exp (-(γ * dY z y'))))
    (hd₁ : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k, ∀ z ∈ Pc, d₁ X ≤ dY (pos i k) z)
    (hd₂ : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k, ∀ z ∈ Pc', d₂ X ≤ dY (pos i k) z)
    (hd₀ : ∀ z ∈ Pc, ∀ z' ∈ Pc', d₀ ≤ dY z z' ∧ d₀ ≤ dY z' z)
    (hd₁Z : ∀ X ∈ 𝒳, ∃ z ∈ Pc, dZ z X ≤ d₁ X) (hd₂Z : ∀ X ∈ 𝒳, ∃ z ∈ Pc', dZ z X ≤ d₂ X)
    (hd₁0 : ∀ X ∈ 𝒳, 0 ≤ d₁ X) (hd₂0 : ∀ X ∈ 𝒳, 0 ≤ d₂ X) (hdM0 : ∀ X ∈ 𝒳, 0 ≤ dM X)
    (htri : ∀ X ∈ 𝒳, d₀ ≤ d₁ X + d₂ X + M₀ * dM X + 2 * M₀ + 2)
    (hd₀sep : dsep - 2 * M₀ - 2 ≤ d₀)
    (hpol₁ : ∀ z ∈ Pc,
      ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * dZ z X)) * Real.exp (-((κ - 1) * dM X)) ≤ 32 * Kpol)
    (hpol₂ : ∀ z ∈ Pc',
      ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * dZ z X)) * Real.exp (-((κ - 1) * dM X)) ≤ 32 * Kpol)
    (hPc' : (Pc'.card : ℝ) ≤ pβ) (hDDV₀ : DDV₀ = ∑ X ∈ 𝒳, algebraMapInv (DDE X))
    (hdYs : ∀ x y, dY x y = dY y x)
    (hfib : ∀ y, ((univ.filter fun j ↦ π' j = y).card : ℝ) ≤ 4)
    (hdPs : ∀ j, dP j = dPs (π' j)) (hdPz : ∀ y, ∀ z ∈ Qc, (dPs y : ℝ) ≤ dY y z)
    (hC₁ : 0 ≤ C₁)
    (hrow₁ : ∀ j y', ∑ j' ∈ univ.filter (fun j' ↦ π' j' = y'), ‖A₁ (t c') j j'‖ ≤
      C₁ * εc * ∑ z ∈ Qc, Real.exp (-(γ * dY (π' j) z)) * Real.exp (-(γ * dY z y')))
    (hcol₁ : ∀ j' y, ∑ j ∈ univ.filter (fun j ↦ π' j = y), ‖A₁ (t c') j j'‖ ≤
      C₁ * εc * ∑ z ∈ Qc, Real.exp (-(γ * dY y z)) * Real.exp (-(γ * dY z (π' j'))))
    (hCK₁ : C₁ * sF ^ 2 ≤ CK)
    (hrow₂ : ∀ j y', ∑ j' ∈ univ.filter (fun j' ↦ π' j' = y'), ‖A₂ j j'‖ ≤
      CH ^ 2 * εc * εc' * ∑ z ∈ Qc, ∑ z' ∈ Qc',
        (Real.exp (-(γ * dY (π' j) z)) * Real.exp (-(γ * dY z z')) *
            Real.exp (-(γ * dY z' y')) +
          Real.exp (-(γ * dY (π' j) z')) * Real.exp (-(γ * dY z' z)) *
            Real.exp (-(γ * dY z y'))))
    (hsepQ : ∀ z ∈ Qc, ∀ z' ∈ Qc', dsep ≤ dY z z') (hQc : (Qc.card : ℝ) ≤ pβ) :
    treeRootNorm b' hG (diamWeight ϑ d)
        (-(∑ j, ∑ j', K t j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
          ∑ X ∈ 𝒳, ExteriorAlgebra.map (F t) (E X t) -
          algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (E X t))) ≤
      4 * hG ^ 2 * CK * eS ^ (2 * ε) + 650 * Kpol * eS ^ (1 / 4 - 7 * ε) ∧
    treeSumNorm b' hG (setDistWeight ϑ dP) (DV (t c')) ≤ qx * CV * hG ^ 2 * pβ ∧
    treeRootNorm b' hG (setDistWeight ϑ dP) (DV (t c')) ≤ qx * CV * hG ^ 2 ∧
    treeSumNorm b' hG (fun _ ↦ 1) DDV + ‖DDV₀‖ ≤
      qx ^ 2 * CV * hG ^ 2 * pβ * Real.exp (-(ϑ * (dsep - 4 * M₀ - 6))) := by
  have hsF1 : 1 ≤ sF := by
    rw [hsF]
    exact one_le_pow₀ ((one_le_div hγ).2 (by linarith))
  have hsF0 : 0 ≤ sF := zero_le_one.trans hsF1
  have hϑγ2 : ϑ ≤ γ / 2 := by linarith
  have hDE : ∀ᶠ w in 𝓝 (t c'), ∀ X ∈ 𝒳, ∀ S, HasDerivAt
      (fun z ↦ b.ExteriorAlgebra.repr (E X (update (update t c' w) c z)) S)
      (b.ExteriorAlgebra.repr (DE X w) S) (t c) :=
    Filter.eventually_of_mem (Metric.closedBall_mem_nhds (t c') (half_pos htx)) hDEb
  have hK₄ := treeSumNorm_mixedPlacements_add_norm_le b b' F g g' G' 𝒳 𝒳c 𝒳c' E DE DE' DDE supp
    eX dM Pc Pc' dZ π' pos dY d₁ d₂ d₀ DDV₀ c c' hcc hsep hsF1 hhL (zero_le_one.trans hhG) hϑ
    hγ.le (zero_le_one.trans hKpol) heS hM hϑγ hϑM htx hqx hεc0 hεc'0 hEan hE htc htc' ht hsupp
    hleg hloc hsuppD hloc' hsuppD' hlocDD hsuppDD h𝒳c₁ h𝒳c'₂ hDEb hDEd hDE' hDDE hdY0 hsumY hmaj
    hmaj' hmajM hd₁ hd₂ hd₀ hd₁Z hd₂Z hd₁0 hd₂0 hdM0 htri hd₀sep hpol₁ hpol₂ hPc hPc' hεc hεc'
    hwE hCH hDDV₀
  have hA₁ := sum_sum_norm_mul_setDistWeight_le_of_chain (A₁ (t c')) π' dP dPs dY Qc hϑ hϑγ2 hC₁
    hεc0 hsF0 hdY0 hdYs hsumY hfib hdPs hdPz hrow₁ hcol₁ hQc hCK₁
  have hA₂ := sum_sum_norm_le_of_mixedChain A₂ π' dY Qc Qc' hγ.le hεc0 hεc'0 hsF0 hdY0 hdYs
    hsumY hfib hrow₂ hsepQ hQc hεc hεc'
  exact treeNorms_polymerInteraction_le_of_mixedSplit b b' F g g' G' 𝒳 𝒳c E DE DE' DDE K supp d
    eX DX dM dXP dP Pc dZ π' pos dY A₁ A₂ DV DDV DDV₀ c c' hcc _hsmall₁ _hsmall₂ _hsmall₃ hsep hsF
    hCV hhL hhG hϑ hγ hγ1 hKpol heS hM hϑγ hϑM htx hqx hεc0 hpβ hCK0 hEan hE htc ht hsupp hleg
    hfix hd0 hd hDX hdiam hpol hQ h𝒳c hloc hDE hsuppD hmeet hcount hA₁.1 hA₁.2 hA₂ hK hF hDV hdY0
    hdYtri hsumY hmaj heX hXP hdZ hcmp hdXP hpolD hPc hεc hwE hCK hCH hdA₁ hF' hG' hDE' hDDE hdDV
    hK₄

end AbelianGauge
