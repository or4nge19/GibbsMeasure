/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapCurlFormTermsChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionSplitGradient
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerCubicGradientDomainChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerQuarticGradientChart

/-!
# The derivative of `V` of CMP 102b through the split, for every chart

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, (80), (88)–(96) (D.md:38–40, :89–153; F.md:87–93). The split of
TowerActionSplitGradient reads the (0.4) chart through P5c on `Ω₀` and P5b at (0.4), through the
restricted curl forms of TowerRestrictedCurlForm (whose P4c consumes the (73) of (0.4)) and through
the differentiability of the (0.4) linearising map. Here each piece is stated for EVERY chart: every
`Φ` with the fields (1)–(2) of the bundle `IsLayeredChart` reviewed by RV89 (T1, with the flat `H`)
and `D = linearizingMap (Φ - Φ′(0)) H`, on the ball `min (ρ / 8) (1 / (4 K η + 1))` of
`IsLayeredChart.linearizingMap_spec` (`K = 24 M / ρ²`). The pieces that contain `D′(A′)` are
REDUCTIONS to the chart-free kernels (`hKΔ`, `hH`) and to the bound (73) at the point `A′`
(`hw0`). The chart-free constants are existential and chosen before the algebra and the chart;
the dependence on the chart constants is explicit. No guard `2 (R + 1) ≤ L N`.

* `exists_norm_fderiv_sum_sub_weightedWilsonActionC_single_le_of_isLayeredChart`: the field
  `∇V₀(Z)` of size `(-3)` per link (TowerActionSplitGradient:192), a REDUCTION to T1;
* `exists_norm_sum_indicator_mul_curl_single_smul_curl_linearizingMap_le_of_isLayeredChart`: P4a
  at the restricted curl form with (55) (TowerRestrictedCurlForm:421), a REDUCTION to T1;
* `exists_hasFDerivAt_restrictedCurlForm_linearizingMap_of_rate`: the quadratic part `V_q` of `V`
  through the chain rule with its per-link bound (TowerRestrictedCurlFormPairing:160);
* `exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv_linearizingMap_of_rate`: the derivative of
  `V` through the split with the per-link bounds of its pieces (TowerActionSplitGradient:277).
-/

@[expose] public section

open Finset Matrix Metric NormedSpace

universe uA

namespace LatticeGauge

section Uniform

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

open Classical in
/-- **CMP 102b: the field `∇V₀(Z)` of size `(-3)` per link, for every chart** ((90), (91)–(96),
D.md:107–153; at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form
is owed; uniformity in `N`, `K`, `Ω` is not asserted here: the chart constants are bound after the
tower). A REDUCTION to T1 (`IsLayeredChart Φ H ρ M η`, every `Φ` with the fields (1)–(2) of the
bundle reviewed by RV89). There are `B_c, B_q ≥ 0` and `ϱ₀`, depending on `d` and `L ≥ 2` only (the
constants of `exists_norm_deriv_flatCubic_halfSum_le_of_domain_of_isLayeredChart` and of
`exists_norm_deriv_quarticRemainder_halfSum_le_of_isLayeredChart`), such that for every
finite-dimensional C⋆-algebra, every tower (no volume bound), every depth, every domain sequence
with `ϱ ≥ ϱ₀`, every complete axial order, every chart `Φ` with T1 and `D` its linearising map, with
`a = min (ρ / 8) (1 / (4 K η + 1))`, `K = 24 M / ρ²`, `b_c = B_c 2 K`, `b_q = B_q 2 K`, every `A′`
with `‖A′‖ < a` in the ball (77) (`‖A′‖ ≤ r`, first differences at most `r ℓ⁻²`: the hypotheses of
the source), every trace `τ` with `τ (u*) = τ (u)*`, at `Z = A′ − H D(A′)`: the derivative of
`R = q_c − 𝒜_c` (`c_p = 1_{p ⊂ Ω₀}`) in the direction `u δ_l` is at most
`‖τ‖ (C₅c + C₅b a) r² ℓ(l)^{-3} ‖u‖`, `C₅c = 8 (d − 1) (1 + b_c a)² (20 L³ + 2 L⁴) + 48 d (1 + b_c
a)² L²` (P5c on `P_in(Ω₀)`) and `C₅b = (64/3) (d − 1) ((1 + b_q a) L)³ e^{4 (1 + b_q a) a L}` (P5b
at `W = 1`). The proof of `exists_norm_fderiv_sum_sub_weightedWilsonActionC_towerFlat_single_le`
with the every-chart forms of P5c and P5b; no guard `2 (R + 1) ≤ L N`. -/
theorem exists_norm_fderiv_sum_sub_weightedWilsonActionC_single_le_of_isLayeredChart
    [Nonempty ι] (hL : 2 ≤ L) :
    ∃ BHc ≥ 0, ∃ BHq ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (A : Type uA) [CStarAlgebra A] [FiniteDimensional ℂ A] (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Φ : ScaledSup (layerCurlScaling A L K N Ω) →
          (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (ρc M η : ℝ),
        IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρc M η →
      ∀ D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → A,
        D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o) →
      ∀ a Bc Bq : ℝ, a = min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
        Bc = BHc * (2 * (24 * M / ρc ^ 2)) → Bq = BHq * (2 * (24 * M / ρc ^ 2)) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        ∀ τ : A →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) → (∀ u, τ (star u) = star (τ u)) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖fderiv ℂ (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) Z p * curlC (Pi.single · 1) Z p) / 2) -
              weightedWilsonActionC (Pi.single · 1) τ
                (fun p ↦ if p.corners (Pi.single · 1) ⊆
                  (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) Z)
            (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o (D A')))
            (Pi.single l u)‖ ≤
            ‖τ‖ * ((8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + Bc * a) ^ 2 *
                (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4) +
                48 * (Fintype.card ι : ℝ) * (1 + Bc * a) ^ 2 * (L : ℝ) ^ 2 +
              ((64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + Bq * a) * L) ^ 3 *
                Real.exp (4 * ((1 + Bq * a) * a * L)) * a)) *
              r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨BHc, hBHc, ϱ₁, H₁⟩ :=
    exists_norm_deriv_flatCubic_halfSum_le_of_domain_of_isLayeredChart (ι := ι) (L := L) hL
  obtain ⟨BHq, hBHq, ϱ₂, H₂⟩ :=
    exists_norm_deriv_quarticRemainder_halfSum_le_of_isLayeredChart (ι := ι) (L := L) hL
  refine ⟨BHc, hBHc, BHq, hBHq, max ϱ₁ ϱ₂, fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' Φ ρc M η hch D hD
    a Bc Bq ha hBc hBq A' hA' r hr hgrad τ hτ hτs l u ↦ ?_⟩
  subst hD
  have hM : 0 ≤ M := (norm_nonneg _).trans (hch.norm_le 0 (mem_ball_self hch.pos))
  have hη : 0 ≤ η := (norm_nonneg _).trans hch.norm_H_le
  have ha0 : 0 ≤ a := (norm_nonneg _).trans hA'.le
  have hBq0 : 0 ≤ Bq := by
    rw [hBq]
    positivity
  obtain ⟨P, hP⟩ : ∃ P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι),
      ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) :=
    ⟨univ.filter fun p ↦ p.corners (Pi.single · 1) ⊆
      (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))), fun p ↦ by simp⟩
  have hGA := fderiv_sum_sub_weightedWilsonActionC_one_eq_deriv_add_deriv
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) τ hτ P
    (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      then (1 : ℂ) else 0)
    (fun p hp ↦ by rw [hP] at hp; simp [hp]) (fun p hp ↦ by rw [hP] at hp; simp [hp])
    (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
      (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o) A')))
    (Pi.single l u)
  beta_reduce at hGA
  rw [hGA]
  have h1 := H₁ ϱ ((le_max_left _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' Φ ρc M η hch a Bc ha hBc
    A' hA' r hr hgrad _ rfl P hP τ hτ hτs l u
  have h2 := H₂ ϱ ((le_max_right _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' Φ ρc M η hch a Bq ha hBq
    A' hA' _ rfl 1 τ P l u
  have hs : 0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
    have := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
      l.site
    positivity
  have hA0 := norm_nonneg A'
  have h3 : ‖A'‖ ^ 3 ≤ a * r ^ 2 := by
    have hsq : ‖A'‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hA0 hr 2
    calc ‖A'‖ ^ 3 = ‖A'‖ * ‖A'‖ ^ 2 := by ring
      _ ≤ a * r ^ 2 := mul_le_mul hA'.le hsq (pow_nonneg hA0 2) ha0
  have hCq : 0 ≤ (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + Bq * a) * L) ^ 3 *
      Real.exp (4 * ((1 + Bq * a) * a * L)) := by positivity
  have key : ‖τ‖ * ((64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + Bq * a) * L) ^ 3 *
      Real.exp (4 * ((1 + Bq * a) * a * L))) * ‖A'‖ ^ 3 *
      (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ ≤
      ‖τ‖ * ((64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + Bq * a) * L) ^ 3 *
      Real.exp (4 * ((1 + Bq * a) * a * L))) * (a * r ^ 2) *
      (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg (norm_nonneg τ) hCq)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hs) (norm_nonneg u)
  refine (norm_add_le _ _).trans ((add_le_add h1 (h2.trans key)).trans_eq ?_)
  ring

open Classical in
/-- **CMP 102b P4a at the restricted curl form `Δ₁^c` with (55), for every chart: (88) lines 1–2**
(D.md:91–97 on the plaquettes of `Ω₀`, F.md:87–93; at the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed; uniformity in `N`, `K`, `Ω` is not asserted here: the
chart constants are bound after the tower). A REDUCTION to T1 (every `Φ` with the fields (1)–(2) of
the bundle reviewed by RV89). There are `B₁ ≥ 0` and `ϱ₀`, depending on `d` and `L ≥ 2` only (the
constant of the chart-free `exists_norm_curlForm_towerFlatVariationalH_le`), such that for every
finite-dimensional C⋆-algebra, every tower (no volume bound), every depth, every domain sequence
with `ϱ ≥ ϱ₀`, every complete axial order, every chart `Φ` with T1 and `D` its linearising map,
every `A′` with `‖A′‖ < min (ρ / 8) (1 / (4 K η + 1))` (`K = 24 M / ρ²`) and every fine link `l`,
with `c_p = 1_{p ⊂ Ω₀}`: `‖∑_p (c_p ε(l, p)) • curl (H D(A′))(p)‖ ≤ 2 K (B₁ + 8 d η) ‖A′‖²
ℓ(l)^{-3}`. The proof of
`exists_norm_sum_indicator_mul_curl_single_smul_curl_towerFlatVariationalH_le` with T1 of the chart
in place of T1 at (0.4); no guard `2 (R + 1) ≤ L N`. -/
theorem exists_norm_sum_indicator_mul_curl_single_smul_curl_linearizingMap_le_of_isLayeredChart
    [Nonempty ι] (hL : 2 ≤ L) :
    ∃ B₁ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (A : Type uA) [CStarAlgebra A] [FiniteDimensional ℂ A] (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Φ : ScaledSup (layerCurlScaling A L K N Ω) →
          (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (ρc M η : ℝ),
        IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρc M η →
      ∀ D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → A,
        D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o) →
      ∀ A' : ScaledSup (layerCurlScaling A L K N Ω),
        ‖A'‖ < min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            ((if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0) * curl (Pi.single · 1) (Pi.single l (1 : ℂ)) p) •
              curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                (D A'))) p‖ ≤
            2 * (24 * M / ρc ^ 2) * (B₁ + 8 * Fintype.card ι * η) * ‖A'‖ ^ 2 *
              (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
  obtain ⟨B₁, ϱ₁, hB₁, H₁⟩ := exists_norm_curlForm_towerFlatVariationalH_le ι L hL
  refine ⟨B₁, hB₁, max ϱ₁ 2, fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' Φ ρc M η hch D hD A' hA' l ↦ ?_⟩
  have hϱ1 : ϱ₁ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : 2 ≤ ϱ := (le_max_right _ _).trans hϱ
  have hM : 0 ≤ M := (norm_nonneg _).trans (hch.norm_le 0 (mem_ball_self hch.pos))
  have hη : 0 ≤ η := (norm_nonneg _).trans hch.norm_H_le
  obtain ⟨-, hDB⟩ := hch.linearizingMap_spec
  have hDle : ‖D A'‖ ≤ 2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2 := by
    rw [hD]
    exact (hDB A' (mem_ball_zero_iff.2 hA')).2.1
  have hHD : ‖towerFlatVariationalH A L K N Ω o (D A')‖ ≤ η * (2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2) :=
    ((towerFlatVariationalH A L K N Ω o).le_opNorm _).trans
      (mul_le_mul hch.norm_H_le hDle (norm_nonneg _) hη)
  obtain ⟨W, hW⟩ : ∃ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      W = ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
        (D A')) := ⟨_, rfl⟩
  have hWM : ∀ l', ‖W l'‖ ≤ η * (2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2) := fun l' ↦ by
    rw [hW]
    refine (((CurlNorm.norm_le_iff (norm_nonneg _)).1 le_rfl).1 l').trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀
      (Multiscale.one_le_layerScale (k := K) (Ω := Ω) (by omega) _))).trans hHD
  have hsplit := sum_mul_smul_eq_sum_smul_sub_sum
    (fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
        then (1 : ℂ) else 0)
    (fun p ↦ curl (Pi.single · 1) (Pi.single l (1 : ℂ)) p)
    (fun p ↦ curl (Pi.single · 1) W p)
  have hfull := sum_curl_single_smul_curl_eq_curlForm
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W l
  beta_reduce at hsplit
  have hF := norm_sum_sub_indicator_mul_curl_single_smul_curl_le hΩ hϱ2 W (by positivity) hWM l
  have h1 := H₁ ϱ hϱ1 N K Mc Ω hΩ o ho ho' A (D A') l
  rw [← hW] at h1
  rw [← hW, hsplit, hfull]
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) l.site
  have hℓ3 : 0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by positivity
  have h1' : B₁ * ‖D A'‖ *
      (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ ≤
      B₁ * (2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2) * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDle hB₁) hℓ3
  refine (norm_sub_le _ _).trans ((add_le_add (h1.trans h1') hF).trans_eq ?_)
  ring

open Classical in
/-- **CMP 102b (88) and (89) at the restricted curl form `Δ₁^c` through the chain rule, with the
bound, for every chart** ((80), (87)–(89), D.md:38–40, :89–105, on the plaquettes of `Ω₀`,
F.md:87–93; at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed; uniformity in `N`, `K`, `Ω` is not asserted here: the chart constants are bound after the
tower). A REDUCTION to the entry kernel of `Δ₁ H` (premise `hKΔ`), to the kernel bound (161)
(premise `hH`), to T1 (every `Φ` with the fields (1)–(2) of the bundle reviewed by RV89) and to the
bound (73) at the point `A′` (premise `hw0`). For every rate `δ > 0` there are `B₆ ≥ 0` and `ϱ₀`
(chart-free, chosen before the algebra, the chart and the point) such that, with `D` the linearising
map of the chart, `K = 24 M / ρc²`, `a = min (ρc / 8) (1 / (4 K η + 1))` and `B_p` the constant of
`exists_norm_sum_indicator_smul_curl_mul_curl_fderiv_linearizingMap_le_of_rate`, at every `A′` with
`‖A′‖ < a` at which `D′(A′)` has (73), for every trace `τ`, the quadratic part
`V_q(B) = q_c(B − H D(B)) − q_c(B)` of `V` has at `A′` a derivative `ℓ` with
`ℓ v = −⟨W₀, Δ₁^c v⟩ − ⟨A′, Δ₁^c W′⟩ + ⟨W₀, Δ₁^c W′⟩` (`W₀ = H D(A′)`, `W′ = H D′(A′) v`; lines 1–4
of (88) and (89); READING. Printed (journal p. 291, read on the scan): no sign between the two terms
of (89). Used: their difference, the sign forced by (87).) and `‖ℓ (δ_l u)‖ ≤ ‖τ‖ (2 K (B₆ + 8 d η)
+ B_p + B_p η 2 K a) ‖A′‖² ℓ(l)^{-3} ‖u‖`. The proof of
`exists_hasFDerivAt_restrictedCurlForm_towerFlatLinearizingMap` with the every-chart forms of P4a
and P4c and with the differentiability of `D` at `A′` from the analyticity of
`IsLayeredChart.linearizingMap_spec`; no guard `2 (R + 1) ≤ L N`. -/
theorem exists_hasFDerivAt_restrictedCurlForm_linearizingMap_of_rate [Nonempty ι]
    (hL : 2 ≤ L) {B₁ δ₁ ϱ₁ : ℝ} (hB₁ : 0 ≤ B₁) (hδ₁ : 0 < δ₁)
    (hKΔ : ∀ ϱ : ℝ, ϱ₁ ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)) *ᵥ
            fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
              ((x, ν), ())‖ ≤
          B₁ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
            (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    {B₀ δ₀ ϱH : ℝ} (hB₀ : 0 ≤ B₀) (hδ₀ : 0 < δ₀)
    (hH : ∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
          B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B₆ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (A : Type uA) [CStarAlgebra A] [FiniteDimensional ℂ A] (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Φ : ScaledSup (layerCurlScaling A L K N Ω) →
          (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (ρc M η : ℝ),
        IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρc M η →
      ∀ D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → A,
        D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o) →
      ∀ (A' : ScaledSup (layerCurlScaling A L K N Ω)) (K₄ : ℝ), 0 ≤ K₄ →
        ‖A'‖ < min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
        (∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
            (c : retainedBonds L N K Ω j),
            ‖fderiv ℂ D A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
              K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
                Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
              Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                  towerCorner L N K j c.1.site
                else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                  (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
                (Multiscale.layerCorner L K Ω l.site))) * ‖u‖) →
        ∀ Bp : ℝ, Bp =
          (B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
            Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
            ((L : ℝ) ^ (Fintype.card ι + 4) *
              (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) +
            8 * Fintype.card ι * (B₀ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
              ((L : ℝ) ^ (Fintype.card ι + 4) *
                (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                  Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4)))))))
          →
        ∀ τ : A →L[ℂ] ℂ, (∀ x y, τ (x * y) = τ (y * x)) →
        ∃ ℓ : ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] ℂ,
          HasFDerivAt (fun B' : ScaledSup (layerCurlScaling A L K N Ω) ↦
            ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then (1 : ℂ) else 0) *
              (τ (curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L K N Ω o
                  (D B'))) p *
                curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L K N Ω o
                  (D B'))) p) / 2) -
            ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then (1 : ℂ) else 0) *
              (τ (curlC (Pi.single · 1) (ScaledSup.toFun B') p *
                curlC (Pi.single · 1) (ScaledSup.toFun B') p) / 2)) ℓ A' ∧
          (∀ v, ℓ v =
            -∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then (1 : ℂ) else 0) *
              τ (curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (D A'))) p *
                curl (Pi.single · 1) (ScaledSup.toFun v) p) -
            τ (∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) (ScaledSup.toFun A') p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ D A' v))) p)) +
            τ (∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (D A'))) p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ D A' v))) p))) ∧
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
            ‖ℓ (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
              ‖τ‖ * ((2 * (24 * M / ρc ^ 2) * (B₆ + 8 * Fintype.card ι * η) + Bp +
                Bp * (η * (2 * (24 * M / ρc ^ 2))) *
                  min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))) *
                ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨B₆, hB₆, ϱ₆, H₆⟩ :=
    exists_norm_sum_indicator_mul_curl_single_smul_curl_linearizingMap_le_of_isLayeredChart
      (ι := ι) (L := L) hL
  obtain ⟨ϱ₅, H₅⟩ := exists_norm_sum_indicator_smul_curl_mul_curl_fderiv_linearizingMap_le_of_rate
    (ι := ι) (L := L) hL hB₁ hδ₁ hKΔ hB₀ hδ₀ hH hδ
  refine ⟨B₆, hB₆, max ϱ₅ ϱ₆, fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' Φ ρc M η hch D hD A' K₄ hK₄
    hA' hw0 Bp hBp τ hτ ↦ ?_⟩
  have hϱ5 : ϱ₅ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ6 : ϱ₆ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hM : 0 ≤ M := (norm_nonneg _).trans (hch.norm_le 0 (mem_ball_self hch.pos))
  have hη : 0 ≤ η := (norm_nonneg _).trans hch.norm_H_le
  obtain ⟨hDan, -⟩ := hch.linearizingMap_spec
  have hD' : DifferentiableAt ℂ D A' := by
    rw [hD]
    exact (hDan A' (mem_ball_zero_iff.2 hA')).differentiableAt
  have HP4a := H₆ ϱ hϱ6 A N K Mc Ω hΩ o ho ho' Φ ρc M η hch D hD A' hA'
  have HP4c := H₅ ϱ hϱ5 A N K Mc Ω hΩ o ho ho' Φ ρc M η hch D hD A' K₄ hK₄ hA' hw0
  rw [← hBp] at HP4c
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = η * (2 * (24 * M / ρc ^ 2)) := ⟨_, rfl⟩
  obtain ⟨ac, hac⟩ : ∃ ac : ℝ, ac = min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) := ⟨_, rfl⟩
  rw [← he] at HP4c
  rw [← hac] at hA'
  have hT2 : 0 ≤ e := by
    rw [he]
    positivity
  have hCν := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₁ / 2) (by linarith)
  have hC0 := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₀ / 2) (by linarith)
  have hCb := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ / 2 / 2 / 4) (by linarith)
  have h2' : 0 ≤ 1 + 2 / (δ / 2 / 2) := by
    have : 0 < δ / 2 / 2 := by linarith
    positivity
  have hBp0 : 0 ≤ Bp := by
    rw [hBp]
    positivity
  obtain ⟨ℓ, hℓ, hval⟩ := exists_hasFDerivAt_sum_curlC_sq_comp_sub_sub
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) τ hτ
    (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      then (1 : ℂ) else 0)
    (ScaledSup.equiv (layerCurlScaling A L K N Ω) :
      ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] _)
    (towerFlatVariationalH A L K N Ω o) hD'
  have hform : ∀ v, ℓ v =
      -∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
          then (1 : ℂ) else 0) *
        τ (curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (D A'))) p *
          curl (Pi.single · 1) (ScaledSup.toFun v) p) -
      τ (∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
          then (1 : ℂ) else 0) •
        (curl (Pi.single · 1) (ScaledSup.toFun A') p *
          curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (fderiv ℂ D A' v))) p)) +
      τ (∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
          then (1 : ℂ) else 0) •
        (curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (D A'))) p *
          curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (fderiv ℂ D A' v))) p)) := fun v ↦ by
    have hv := hval v
    simp only [ContinuousLinearEquiv.coe_coe, ScaledSup.equiv_apply, ScaledSup.toFun_sub,
      curlC] at hv
    rw [hv]
    exact sum_mul_map_curl_sub_mul_curl_sub_eq _ τ _ _ _ _ _
  refine ⟨ℓ, hℓ, hform, fun l u ↦ ?_⟩
  rw [← he, ← hac, hform, ScaledSup.toFun_ofFun]
  have hP4a := HP4a l
  have hP4c := HP4c l u
  have h1 := sum_mul_map_curl_mul_curl_single_eq
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) τ
    (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      then (1 : ℂ) else 0)
    (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
      (D A'))) l u
  beta_reduce at h1
  rw [h1]
  have hℓl := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
    l.site
  have hs : 0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by positivity
  have hA0 := norm_nonneg A'
  have hu := norm_nonneg u
  have ht1 : ‖τ ((∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ((if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
          then (1 : ℂ) else 0) * curl (Pi.single · 1) (Pi.single l (1 : ℂ)) p) •
          curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (D A'))) p) * u)‖ ≤
      ‖τ‖ * (2 * (24 * M / ρc ^ 2) * (B₆ + 8 * Fintype.card ι * η) *
      ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) :=
    (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hP4a hu)) (norm_nonneg _))
  have ht2 := (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hP4c.1 (norm_nonneg τ))
  have ht3 := (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hP4c.2 (norm_nonneg τ))
  have hcube : (Bp * e) * ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ ≤
      (Bp * e) * ac * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    have h3 : ‖A'‖ ^ 3 ≤ ac * ‖A'‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hA'.le (pow_nonneg hA0 2)
      calc ‖A'‖ ^ 3 = ‖A'‖ * ‖A'‖ ^ 2 := by ring
        _ ≤ ac * ‖A'‖ ^ 2 := h
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hBp0 hT2)
    calc (Bp * e) * ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖
        = ((Bp * e) * ‖A'‖ ^ 3) * ((Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by ring
      _ ≤ ((Bp * e) * (ac * ‖A'‖ ^ 2)) * ((Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have ht3' := ht3.trans (mul_le_mul_of_nonneg_left hcube (norm_nonneg τ))
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_neg _).trans_le ht1) ht2)) ht3').trans_eq ?_)
  ring

open Classical in
/-- **CMP 102b: the derivative of `V` through the split, with the per-link bounds of its pieces, for
every chart** ((80), (84), (88)–(96), D.md:38–40, :67, :89–153; at the flat background (U₀ = 1), the
§F use of CMP 102b; the regular-background form is owed; uniformity in `N`, `K`, `Ω` is not asserted
here: the chart constants are bound after the tower). A REDUCTION to the entry kernel of `Δ₁ H`
(premise `hKΔ`), to the kernel bound (161) (premise `hH`), to T1 (every `Φ` with the fields (1)–(2)
of the bundle reviewed by RV89) and to the bound (73) at the point `A′` (premise `hw0`). For every
rate `δ > 0` there are chart-free `B_c, B_q, B₆ ≥ 0` and `ϱ₀` such that, with `D` the linearising
map of the chart, `K = 24 M / ρc²`, `a = min (ρc / 8) (1 / (4 K η + 1))`, `b_c = B_c 2 K`,
`b_q = B_q 2 K` and `B_p` the constant of
`exists_norm_sum_indicator_smul_curl_mul_curl_fderiv_linearizingMap_le_of_rate`, at every `A′` with
`‖A′‖ < a` at which `D′(A′)` has (73), in the ball (77) (`‖A′‖ ≤ r`, first differences at most
`r ℓ⁻²`: the hypotheses of the source) and for every trace `τ` with `τ (u*) = τ (u)*`, the
functional `V(B) = 𝒜_c(B − H D(B)) − q_c(B)` has at `A′` a derivative `ℓ` with
`ℓ v = V_q′(A′) v − R′(Z) (v − H D′(A′) v)`, `Z = A′ − H D(A′)`, and per link `‖V_q′(A′)(u δ_l)‖ ≤
‖τ‖ (2 K (B₆ + 8 d η) + B_p + B_p η 2 K a) ‖A′‖² ℓ(l)^{-3} ‖u‖` (with `‖A′‖²`: no weaker than the
`r²` of the (0.4) form, since `‖A′‖ ≤ r`) and `‖R′(Z)(u δ_l)‖ ≤ ‖τ‖ (C₅c + C₅b a) r² ℓ(l)^{-3} ‖u‖`
(the constants of `exists_norm_fderiv_sum_sub_weightedWilsonActionC_single_le_of_isLayeredChart`).
The proof of `exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv` with the every-chart pieces; no
guard `2 (R + 1) ≤ L N`. The third piece `R′(Z) (H D′(A′) (u δ_l))` is the field of size `(-3)`
paired by P6 (`exists_norm_sum_mul_towerFlatVariationalH_fderiv_le_of_rate`). -/
theorem exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv_linearizingMap_of_rate [Nonempty ι]
    (hL : 2 ≤ L) {B₁ δ₁ ϱ₁ : ℝ} (hB₁ : 0 ≤ B₁) (hδ₁ : 0 < δ₁)
    (hKΔ : ∀ ϱ : ℝ, ϱ₁ ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)) *ᵥ
            fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
              ((x, ν), ())‖ ≤
          B₁ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
            (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    {B₀ δ₀ ϱH : ℝ} (hB₀ : 0 ≤ B₀) (hδ₀ : 0 < δ₀)
    (hH : ∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
          B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ BHc ≥ 0, ∃ BHq ≥ 0, ∃ B₆ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (A : Type uA) [CStarAlgebra A] [FiniteDimensional ℂ A] (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Φ : ScaledSup (layerCurlScaling A L K N Ω) →
          (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (ρc M η : ℝ),
        IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρc M η →
      ∀ D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → A,
        D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o) →
      ∀ (A' : ScaledSup (layerCurlScaling A L K N Ω)) (K₄ : ℝ), 0 ≤ K₄ →
        ‖A'‖ < min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
        (∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
            (c : retainedBonds L N K Ω j),
            ‖fderiv ℂ D A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
              K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
                Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
              Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                  towerCorner L N K j c.1.site
                else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                  (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
                (Multiscale.layerCorner L K Ω l.site))) * ‖u‖) →
        ∀ Bp : ℝ, Bp =
          (B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
            Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
            ((L : ℝ) ^ (Fintype.card ι + 4) *
              (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) +
            8 * Fintype.card ι * (B₀ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
              ((L : ℝ) ^ (Fintype.card ι + 4) *
                (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                  Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4)))))))
          →
      ∀ a Bc Bq : ℝ, a = min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
        Bc = BHc * (2 * (24 * M / ρc ^ 2)) → Bq = BHq * (2 * (24 * M / ρc ^ 2)) →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        ∀ τ : A →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) → (∀ u, τ (star u) = star (τ u)) →
        ∃ ℓ : ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] ℂ,
          HasFDerivAt (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
            weightedWilsonActionC (Pi.single · 1) τ
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o
                (D B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then 1 else 0) * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          (∀ v, ℓ v =
            fderiv ℂ (fun B' : ScaledSup (layerCurlScaling A L K N Ω) ↦
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L K N Ω
                    o (D B'))) p *
                  curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L K N Ω
                    o (D B'))) p) / 2) -
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) (ScaledSup.toFun B') p *
                  curlC (Pi.single · 1) (ScaledSup.toFun B') p) / 2)) A' v -
            fderiv ℂ (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
                ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                  (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                    then (1 : ℂ) else 0) *
                  (τ (curlC (Pi.single · 1) Z p * curlC (Pi.single · 1) Z p) / 2) -
                weightedWilsonActionC (Pi.single · 1) τ
                  (fun p ↦ if p.corners (Pi.single · 1) ⊆
                    (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) Z)
              (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
                (D A')))
              (ScaledSup.toFun v - ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                (fderiv ℂ D A' v)))) ∧
          (∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
            ‖fderiv ℂ (fun B' : ScaledSup (layerCurlScaling A L K N Ω) ↦
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L K N Ω
                    o (D B'))) p *
                  curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L K N Ω
                    o (D B'))) p) / 2) -
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) (ScaledSup.toFun B') p *
                  curlC (Pi.single · 1) (ScaledSup.toFun B') p) / 2)) A'
              (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
              ‖τ‖ * ((2 * (24 * M / ρc ^ 2) * (B₆ + 8 * Fintype.card ι * η) + Bp +
                Bp * (η * (2 * (24 * M / ρc ^ 2))) *
                  min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))) *
                ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖)) ∧
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
            ‖fderiv ℂ (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
                ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                  (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                    then (1 : ℂ) else 0) *
                  (τ (curlC (Pi.single · 1) Z p * curlC (Pi.single · 1) Z p) / 2) -
                weightedWilsonActionC (Pi.single · 1) τ
                  (fun p ↦ if p.corners (Pi.single · 1) ⊆
                    (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) Z)
              (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
                (D A')))
              (Pi.single l u)‖ ≤
              ‖τ‖ * ((8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + Bc * a) ^ 2 *
                  (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4) +
                  48 * (Fintype.card ι : ℝ) * (1 + Bc * a) ^ 2 * (L : ℝ) ^ 2 +
                ((64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + Bq * a) * L) ^ 3 *
                  Real.exp (4 * ((1 + Bq * a) * a * L)) * a)) *
                r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨BHc, hBHc, BHq, hBHq, ϱ₁, H₁⟩ :=
    exists_norm_fderiv_sum_sub_weightedWilsonActionC_single_le_of_isLayeredChart (ι := ι)
      (L := L) hL
  obtain ⟨B₆, hB₆, ϱ₂, H₂⟩ := exists_hasFDerivAt_restrictedCurlForm_linearizingMap_of_rate (ι := ι)
    (L := L) hL hB₁ hδ₁ hKΔ hB₀ hδ₀ hH hδ
  refine ⟨BHc, hBHc, BHq, hBHq, B₆, hB₆, max ϱ₁ ϱ₂, fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' Φ ρc M η
    hch D hD A' K₄ hK₄ hA' hw0 Bp hBp a Bc Bq ha hBc hBq r hr hgrad τ hτ hτs ↦ ?_⟩
  obtain ⟨hDan, -⟩ := hch.linearizingMap_spec
  have hD' : DifferentiableAt ℂ D A' := by
    rw [hD]
    exact (hDan A' (mem_ball_zero_iff.2 hA')).differentiableAt
  obtain ⟨ℓq, hℓq, -, hbq⟩ := H₂ ϱ ((le_max_right _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' Φ ρc M η
    hch D hD A' K₄ hK₄ hA' hw0 Bp hBp τ hτ
  have hRd := differentiableAt_sum_sub_weightedWilsonActionC
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) τ
    (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      then (1 : ℂ) else 0)
    (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    ((ScaledSup.equiv (layerCurlScaling A L K N Ω) : ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
      (A' - towerFlatVariationalH A L K N Ω o (D A')))
  beta_reduce at hRd
  have hG := hasFDerivAt_sub_comp_linearizingChange
    (ScaledSup.equiv (layerCurlScaling A L K N Ω) : ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
    (towerFlatVariationalH A L K N Ω o) hD' hℓq hRd
  refine ⟨_, hG.congr_of_eventuallyEq (Filter.Eventually.of_forall fun B ↦ ?_), fun δ ↦ ?_,
    fun l u ↦ ?_, fun l u ↦ ?_⟩
  · simp only [ContinuousLinearEquiv.coe_coe, ScaledSup.equiv_apply]
    ring
  · rw [hℓq.fderiv]
    rfl
  · rw [hℓq.fderiv]
    exact hbq l u
  · exact H₁ ϱ ((le_max_left _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' Φ ρc M η hch D hD a Bc Bq ha hBc
      hBq A' (by rw [ha]; exact hA') r hr hgrad τ hτ hτs l u

end Uniform

end LatticeGauge
