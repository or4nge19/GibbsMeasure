/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkAnalytic

/-!
# The accumulated determinant activities are analytic in several marks

QED3.tex 31a47c5 l.17963–17969: "`𝔓_j(X, ·)` is analytic on `𝔛_j`". At the carrier objects the
level spaces are the open sup balls `{L^j ‖A‖_∞ < rad_j}` inside the input balls `e_j^{-1+ε}`
(`isLocallyGaugeBounded_of_forall_norm_le`), where every `E^d_j(X, ·)` is complex differentiable
(`exists_chargeCeiling_differentiableAt_chamberDeterminantTerm`), hence analytic (Osgood's lemma).
The tree representation of the normalized logarithm (l.18991–18995) reads the polymer sum
`D(t) = ∑_X 𝔓_*(X, 𝒞(t))` at the marked field `𝒞(t) = ∑_c t_c ĉ_c` of several cells; its uniqueness
step needs `D` continuous on the closed polydisc of radius `t_x/2`.

* `AbelianGauge.exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_flow`: every `𝔓_k(X, ·)`
  is analytic on the open sup ball `{L^k ‖A‖_∞ < rad_k}`: the corollary at the flow sides of
  `exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_of_sides` (ProbeMarkAnalytic.lean,
  the sides as binders; the one-mark statement
  `exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul` is its corollary too).
* `AbelianGauge.exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark_of_sides`:
  the several-mark analyticity at every cube side and every sequence of torus sides with the side
  relations (the sides of the native flow or of the reference torus run from the top pair).
* `AbelianGauge.exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark`:
  `t ↦ ∑_X 𝔓_k(X, ∑_c t_c ĉ_c)` is analytic on the open polydisc `|t|_∞ < ρ_x` whenever
  `ρ_x ∑_c L^k |ĉ_c| ≤ rad_k` on every link (its corollary at the flow sides).

## References

* QED3.tex 31a47c5: l.17963–17969, l.18991–18995.
-/

@[expose] public section

noncomputable section

open Finset Set SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

universe u

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- WEAKER than the print, said first: as
`exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul` (real characters; masses
`0 ≤ m_j ≤ L^{-j}`; the existential `a'` and `ē₀`).
**The accumulated determinant activities are analytic on the level space** (QED3.tex 31a47c5
l.17963–17969), a THEOREM: for radii `rad_j ≤ e_j^{-1+ε}` below `k`, decreasing, every
`𝔓_k(X, ·)` is analytic on the open sup ball `{A | ∀ l, L^k ‖A l‖ < rad_k}` (the print's `𝔛_k`,
l.8422–8424, l.8728–8730, also bounds the first differences; that clause is not used). BINDER ORDER:
as
`exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul` up to `rad`. Proof: the
corollary at the flow sides of `exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_of_sides`
(`chamberFlowSide_eq_mul_succ_and_odd_and_thirteen_le`). -/
theorem exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_flow {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ rad : ℕ → ℝ, (∀ j < k, rad j ≤ ej j ^ (-1 + ε) ∧ rad (j + 1) ≤ rad j) →
      ∀ X, AnalyticOnNhd ℂ (accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          k X)
        {A | ∀ l, ((L ^ k : ℕ) : ℝ) * ‖A l‖ < rad k} := by
  obtain ⟨a', ha', ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_of_sides hρ hρ1 L hL hL5 hε hαh0
      hαh1
  exact ⟨a', ha', ē₀, hē₀, fun m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata rad hrad X ↦
    H (L ^ m) (chamberFlowSide L m T K) k hLM hoddM h4 hthr
      (chamberFlowSide_eq_mul_succ_and_odd_and_thirteen_le hL hL5 hlev) mj ej αχ hdata rad hrad X⟩

/-- A marked field `∑_c t_c ĉ_c` with `|t|_∞ < ρ_x` lies in the open sup ball
`{a ‖A‖_∞ < rad}` when `ρ_x ∑_c a |ĉ_c(l)| ≤ rad` on every link, `0 ≤ a` (`a = L^k` at the use)
and `0 < rad`. -/
theorem mul_norm_sum_mark_lt {σ Λ : Type*} [Fintype σ] (ĉ : σ → Λ → ℝ) {a ρx rad : ℝ}
    (ha : 0 ≤ a) (hrad : 0 < rad) (hĉ : ∀ l, ρx * ∑ u, a * |ĉ u l| ≤ rad) {t : σ → ℂ}
    (ht : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) ρx) (l : Λ) :
    a * ‖∑ u, t u * (ĉ u l : ℂ)‖ < rad := by
  have hn : a * ‖∑ u, t u * (ĉ u l : ℂ)‖ ≤ ∑ u, ‖t u‖ * (a * |ĉ u l|) := by
    calc a * ‖∑ u, t u * (ĉ u l : ℂ)‖ ≤ a * ∑ u, ‖t u * (ĉ u l : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha
      _ = ∑ u, ‖t u‖ * (a * |ĉ u l|) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun u _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          ring
  have hc0 : ∀ u ∈ (univ : Finset σ), 0 ≤ a * |ĉ u l| := fun u _ ↦ mul_nonneg ha (abs_nonneg _)
  have htu : ∀ u, ‖t u‖ < ρx := fun u ↦ by
    have h := Set.mem_univ_pi.1 ht u
    rwa [Metric.mem_ball, dist_zero_right] at h
  rcases (sum_nonneg hc0).eq_or_lt with h0 | hpos
  · have hz : ∀ u, a * |ĉ u l| = 0 := fun u ↦
      (sum_eq_zero_iff_of_nonneg hc0).1 h0.symm u (mem_univ u)
    have hs : ∑ u, ‖t u‖ * (a * |ĉ u l|) = 0 := sum_eq_zero fun u _ ↦ by rw [hz u, mul_zero]
    rw [hs] at hn
    exact hn.trans_lt hrad
  · obtain ⟨u₀, -, hu₀⟩ := (sum_pos_iff_of_nonneg hc0).1 hpos
    have hlt : ∑ u, ‖t u‖ * (a * |ĉ u l|) < ∑ u, ρx * (a * |ĉ u l|) :=
      sum_lt_sum (fun u _ ↦ mul_le_mul_of_nonneg_right (htu u).le (hc0 u (mem_univ u)))
        ⟨u₀, mem_univ u₀, mul_lt_mul_of_pos_right (htu u₀) hu₀⟩
    rw [← Finset.mul_sum] at hlt
    exact hn.trans_lt (hlt.trans_le (hĉ l))

/-- WEAKER than the print, said first: as
`exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_of_sides`; the radius is any `ρ_x` with
`ρ_x ∑_c L^k |ĉ_c| ≤ rad_k` on every link and `0 < rad_k` (the print's mark radius `t_x^+` of
l.17920–17925 is not computed here).
**The determinant part of the normalized logarithm is analytic in several marks, the sides as
binders** (QED3.tex 31a47c5 l.17963–17969 at the marked field `𝒞(t) = ∑_c t_c ĉ_c` of
l.18991–18995), a THEOREM: for the data of
`exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_of_sides` (every cube side `M` and every
sequence of torus sides with the side relations below `k`: the native flow sides or those of the
reference torus run from the top pair), every family of real link fields `ĉ_c` on the torus of
level `k` and every `ρ_x` as above, `t ↦ ∑_{X ∈ 𝒫_k} 𝔓_k(X, ∑_c t_c ĉ_c)` is analytic on the open
polydisc `|t|_∞ < ρ_x`. -/
theorem exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark_of_sides {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (M : ℕ) [NeZero M] (side : ℕ → ℕ) [∀ j, NeZero (side j)] (k : ℕ), L ∣ M →
      Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ (M : ℝ) →
      (∀ j < k, side j = L * side (j + 1) ∧ Odd (side j) ∧ 13 ≤ side j) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ rad : ℕ → ℝ, (∀ j < k, rad j ≤ ej j ^ (-1 + ε) ∧ rad (j + 1) ≤ rad j) → 0 < rad k →
      ∀ (σ : Type u) [Fintype σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * side k)))) (Fin 3) → ℝ)
        (ρx : ℝ),
      (∀ l, ρx * ∑ u, ((L ^ k : ℕ) : ℝ) * |ĉ u l| ≤ rad k) →
      AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ X ∈ connectedPolymers (L * side k),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * side j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (M * side j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * side j))
          (fun j X ↦ if h : side j = L * side (j + 1) then
            (X.image (torusCoarse L (side j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : side j = L * side (j + 1) then
            (connectionScale L (L ^ j) (M * side j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (M * side j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j M h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L M (side j) j (mj j) (ej j) (αχ j))
          k X (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)))
        (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) ρx) := by
  obtain ⟨a', ha', ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_of_sides hρ hρ1 L hL hL5 hε hαh0
      hαh1
  refine ⟨a', ha', ē₀, hē₀, fun M _ side _ k hLM hoddM h4 hthr hsides mj ej αχ hdata rad hrad
    hradk σ _ ĉ ρx hρx ↦ ?_⟩
  have hU : IsOpen (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) ρx) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hgd : Differentiable ℂ fun t : σ → ℂ ↦ fun l ↦ ∑ u, t u * (ĉ u l : ℂ) := by fun_prop
  have hg := hgd.differentiableOn.analyticOnNhd_of_finiteDimensional hU
  have hmaps : MapsTo (fun t : σ → ℂ ↦ fun l ↦ ∑ u, t u * (ĉ u l : ℂ))
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) ρx)
      {A | ∀ l, ((L ^ k : ℕ) : ℝ) * ‖A l‖ < rad k} := fun t ht ↦ by
    simp only [Set.mem_ofPred_eq]
    exact mul_norm_sum_mark_lt ĉ (Nat.cast_nonneg _) hradk hρx ht
  exact Finset.analyticOnNhd_fun_sum _ fun X _ ↦
    (H M side k hLM hoddM h4 hthr hsides mj ej αχ hdata rad hrad X).comp hg hmaps

/-- WEAKER than the print, said first: as
`exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_flow`; the radius is any `ρ_x` with
`ρ_x ∑_c L^k |ĉ_c| ≤ rad_k` on every link and `0 < rad_k` (the print's mark radius `t_x^+` of
l.17920–17925 is not computed here).
**The determinant part of the normalized logarithm is analytic in several marks** (QED3.tex
31a47c5 l.17963–17969 at the marked field `𝒞(t) = ∑_c t_c ĉ_c` of l.18991–18995), a THEOREM: for
the data of `exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_flow`, every family of real
link fields `ĉ_c` on the stop torus and every `ρ_x` as above,
`t ↦ ∑_{X ∈ 𝒫_k} 𝔓_k(X, ∑_c t_c ĉ_c)` is analytic on the open polydisc `|t|_∞ < ρ_x`. Proof: the
corollary at the flow sides of
`exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark_of_sides`. -/
theorem exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ rad : ℕ → ℝ, (∀ j < k, rad j ≤ ej j ^ (-1 + ε) ∧ rad (j + 1) ≤ rad j) → 0 < rad k →
      ∀ (σ : Type u) [Fintype σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ) (ρx : ℝ),
      (∀ l, ρx * ∑ u, ((L ^ k : ℕ) : ℝ) * |ĉ u l| ≤ rad k) →
      AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          k X (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)))
        (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) ρx) := by
  obtain ⟨a', ha', ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark_of_sides hρ hρ1 L hL
      hL5 hε hαh0 hαh1
  exact ⟨a', ha', ē₀, hē₀, fun m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata rad hrad hradk
    σ _ ĉ ρx hρx ↦ H (L ^ m) (chamberFlowSide L m T K) k hLM hoddM h4 hthr
      (chamberFlowSide_eq_mul_succ_and_odd_and_thirteen_le hL hL5 hlev) mj ej αχ hdata rad hrad
      hradk σ ĉ ρx hρx⟩

/-- **Witness** for `mul_norm_sum_mark_lt` at a nonzero copy: one cell, one link, `ĉ = 1`, `a = 1`,
`ρ_x = 1`, `rad = 1` and the mark `t = 1/2`. -/
theorem mul_norm_sum_mark_lt_witness :
    (1 : ℝ) * ‖∑ _u : Unit, (1 / 2 : ℂ) * ((1 : ℝ) : ℂ)‖ < 1 := by
  refine mul_norm_sum_mark_lt (fun (_ : Unit) (_ : Unit) ↦ (1 : ℝ)) zero_le_one one_pos
    (ρx := 1) (fun _ ↦ by simp) (t := fun _ ↦ (1 / 2 : ℂ)) ?_ ()
  refine Set.mem_univ_pi.2 fun _ ↦ ?_
  rw [Metric.mem_ball, dist_zero_right]
  norm_num

/-- info: 'AbelianGauge.exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_flow' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_flow

/-- info: 'AbelianGauge.mul_norm_sum_mark_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul_norm_sum_mark_lt

/-- info: 'AbelianGauge.exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark

/-- info:
'AbelianGauge.exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark_of_sides'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark_of_sides

/-- info: 'AbelianGauge.mul_norm_sum_mark_lt_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul_norm_sum_mark_lt_witness

end AbelianGauge
