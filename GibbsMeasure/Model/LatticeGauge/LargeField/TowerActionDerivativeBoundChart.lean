/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionSplitGradientChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionDerivativeBound

/-!
# CMP 102b (98) and (97) for every chart: the multiplication form

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT IN THE CONSTANTS: S4 COMPILED AT A FIXED GROUP (a READING); PART against
"depend on d and L only". T. Bałaban, CMP 102 (1985) 277, Proposition 4, (97)–(98)
(D.md:155–167). The forms of TowerActionDerivativeBound read the (0.4) chart through two
statements only: the split (`exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv`) and P6
(`exists_norm_sum_mul_towerFlatVariationalH_fderiv_le`). Here both are replaced by their
statements for EVERY chart: every `Φ` with the fields (1)–(2) of the bundle `IsLayeredChart`
reviewed by RV89 (T1, with the flat `H`) and `D = linearizingMap (Φ - Φ′(0)) H`, at every `A′`
of the ball `a = min (ρ / 8) (1 / (4 K η + 1))` of `IsLayeredChart.linearizingMap_spec`
(`K = 24 M / ρ²`) at which `D′(A′)` has the bound (73): the split for every chart
(`exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv_linearizingMap_of_rate`) and P6 for every
map with (73) (`exists_norm_sum_mul_towerFlatVariationalH_fderiv_le_of_rate`). The statements are
REDUCTIONS to the chart-free entry kernel of `Δ₁ H` (premise `hKΔ`), to the kernel bound (161) of
the flat `H` (premise `hH`), to T1 and to (73) at the point `A′` (premise `hw0`). The chart-free
constants are existential and chosen before the chart; the dependence on the chart constants,
on `K₄` and on `n` is explicit (equation binders). No guard `2 (R + 1) ≤ L N`.

* `exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_of_rate`: (98) for every chart
  (TowerActionDerivativeBound:120);
* `exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow_of_rate`: (97) for every chart, at the
  base points of `Ω_j` (TowerActionDerivativeBound:231): PART, the bonds of `Ω_j` whose base point
  lies in `Ω_j`.
-/

@[expose] public section

open Finset Metric
open scoped Matrix

namespace LatticeGauge

section Matrix

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n]
  [DecidableEq n]

local notation "𝕋 " m => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

open Classical in
/-- **CMP 102b (98) for every chart: `|δV/δA′|_(-3) ≤ C₄ ε₃²`** (Proposition 4, D.md:163–167). At
the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed;
uniformity in `N`, `K`, `Ω` is not asserted here: the chart constants are bound after the tower.
WEAKER THAN THE PRINT IN THE CONSTANTS: S4 COMPILED AT A FIXED GROUP (a READING); PART against
"depend on d and L only": the constant depends on the chart constants `(ρ, M, η)`, on `K₄` and on
`n` (the factor `n` of the trace pairing in the P6 step). A REDUCTION to the entry kernel of `Δ₁ H`
(premise `hKΔ`), to the kernel bound (161) (premise `hH`), to T1 (every `Φ` with the fields (1)–(2)
of the bundle reviewed by RV89) and to the bound (73) at the point `A′` (premise `hw0`). For every
rate `δ > 0` there are chart-free `B_c, B_q, B₆ ≥ 0` and `ϱ₀` such that for every tower (no guard,
no volume bound), depth, domain sequence with `ϱ ≥ ϱ₀`, complete axial order, chart with T1, `D` its
linearising map and `n × n` matrix field `A′` with `‖A′‖ < a` at which `D′(A′)` has (73), with `B_p`
the constant of the split, `B_t = B₀ K₄ d L^{d+3} S_L(δ₀/2) L^{d+4} S(δ)` the constant of P6 at
(161), `C_q` the constant of the `V_q` piece and `C_R` that of `R′(Z)` (all equation binders), in
the ball (77) (`‖A′‖ ≤ r`, first differences at most `r ℓ⁻²`: the hypotheses of the source), the
functional `V(B) = 𝒜_c(B − H D(B)) − ½ ∑_{p ⊂ Ω₀} n⁻¹ tr (curl B(p)²)` has at `A′` a derivative
`ℓ v = ∑_b tr (v(b) f(b))` (Bałaban's `δV/δA′ = n f`, RV80 §4) with
`‖f(b)‖ ≤ (C_q + C_R + n B_t C_R a) r² ℓ(b)^{-3}` for every link `b`. The proof of
`exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le` with the split for every chart and P6 for
every map with (73) (TowerLinearizingMapTransposeChart); `‖A′‖² ≤ r²` in the `V_q` piece. -/
theorem exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_of_rate [Nonempty ι]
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
    ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →
          (j : Fin (K + 1)) → retainedBonds L N K Ω j → (Matrix n n ℂ)) (ρc M η : ℝ),
        IsLayeredChart Φ (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) ρc M η →
      ∀ D : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → (Matrix n n ℂ),
        D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) →
      ∀ (A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (K₄ : ℝ), 0 ≤ K₄ →
        ‖A'‖ < min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
        (∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : Matrix n n ℂ) (j : Fin (K + 1))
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
        ∀ Bt Cq CR : ℝ,
        Bt = B₀ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
          Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
          ((L : ℝ) ^ (Fintype.card ι + 4) *
            (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) →
        Cq = 2 * (24 * M / ρc ^ 2) * (B₆ + 8 * Fintype.card ι * η) + Bp +
          Bp * (η * (2 * (24 * M / ρc ^ 2))) * a →
        CR = 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + Bc * a) ^ 2 *
            (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4) +
            48 * (Fintype.card ι : ℝ) * (1 + Bc * a) ^ 2 * (L : ℝ) ^ 2 +
          ((64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + Bq * a) * L) ^ 3 *
            Real.exp (4 * ((1 + Bq * a) * a * L)) * a) →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ,
        ∃ f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
          HasFDerivAt (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (D B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          (∀ v, ℓ v = ∑ b, (ScaledSup.toFun v b * f b).trace) ∧
          ∀ b, ‖f b‖ ≤ (Cq + CR + Fintype.card n * Bt * CR * a) * r ^ 2 *
            (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ := by
  obtain ⟨BHc, hBHc, BHq, hBHq, B₆, hB₆, ϱ₁, H₁⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv_linearizingMap_of_rate (ι := ι) (L := L)
      hL hB₁ hδ₁ hKΔ hB₀ hδ₀ hH hδ
  obtain ⟨ϱ₂, H₂⟩ := exists_norm_sum_mul_towerFlatVariationalH_fderiv_le_of_rate (ι := ι) (L := L)
    hL hB₀ hδ₀ hH hδ
  refine ⟨BHc, hBHc, BHq, hBHq, B₆, hB₆, max ϱ₁ ϱ₂, fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' Φ ρc M η
    hch D hD A' K₄ hK₄ hA' hw0 Bp hBp a Bc Bq ha hBc hBq Bt Cq CR hBt hCq hCR r hr hgrad ↦ ?_⟩
  have hτ : ∀ u v : Matrix n n ℂ, ((Fintype.card n : ℂ)⁻¹ • traceCLM n) (u * v) =
      ((Fintype.card n : ℂ)⁻¹ • traceCLM n) (v * u) := fun u v ↦ by
    simp only [_root_.smul_apply, traceCLM_apply, Matrix.trace_mul_comm u v]
  obtain ⟨ℓ, hℓ, hform, hbq, hbR⟩ := H₁ ϱ ((le_max_left _ _).trans hϱ) (Matrix n n ℂ) N K Mc Ω hΩ
    o ho ho' Φ ρc M η hch D hD A' K₄ hK₄ hA' hw0 Bp hBp a Bc Bq ha hBc hBq r hr hgrad _ hτ
    inv_card_smul_traceCLM_star
  rw [← ha, ← hCq] at hbq
  rw [← hCR] at hbR
  have hτ1 := norm_inv_card_smul_traceCLM_le_one (n := n)
  have hρ : 0 < ρc := hch.pos
  have hη : 0 ≤ η := (norm_nonneg _).trans hch.norm_H_le
  have hM : 0 ≤ M := (norm_nonneg _).trans (hch.norm_le 0 (mem_ball_self hρ))
  have ha0 : 0 < a := by
    rw [ha]
    exact lt_min (by positivity) (by positivity)
  have hAa : ‖A'‖ ≤ a := by
    rw [ha]
    exact hA'.le
  have hBc0 : 0 ≤ Bc := by
    rw [hBc]
    positivity
  have hBq0 : 0 ≤ Bq := by
    rw [hBq]
    positivity
  have hCR0 : 0 ≤ CR := by
    rw [hCR]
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
  have hBt0 : 0 ≤ Bt := by
    rw [hBt]
    positivity
  have hCq0 : 0 ≤ Cq := by
    rw [hCq]
    positivity
  have hsl : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := fun l ↦ by
    have := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
      l.site
    positivity
  -- the arithmetic of one link (typed, short)
  have key : ∀ t x s w : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ x → x ≤ a → x ^ 2 ≤ r ^ 2 → 0 ≤ s → 0 ≤ w →
      t * (Cq * x ^ 2 * s * w) + (t * (CR * r ^ 2 * s * w) +
        (Fintype.card n : ℝ) * (Bt * (t * (CR * r ^ 2)) * x * s * w)) ≤
      (Cq + CR + Fintype.card n * Bt * CR * a) * r ^ 2 * s * w := by
    intro t x s w ht ht1 hx0 hxa hx2 hs hw
    have e1 : t * (Cq * x ^ 2 * s * w) ≤ Cq * r ^ 2 * s * w :=
      (mul_le_of_le_one_left (by positivity) ht1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx2 hCq0) hs) hw)
    have e2 : t * (CR * r ^ 2 * s * w) ≤ CR * r ^ 2 * s * w :=
      mul_le_of_le_one_left (by positivity) ht1
    have hW0 : 0 ≤ Bt * CR * r ^ 2 * s * w := by positivity
    have e3 : (Fintype.card n : ℝ) * (Bt * (t * (CR * r ^ 2)) * x * s * w) ≤
        Fintype.card n * Bt * CR * a * r ^ 2 * s * w := by
      calc (Fintype.card n : ℝ) * (Bt * (t * (CR * r ^ 2)) * x * s * w) =
          (Fintype.card n : ℝ) * ((t * x) * (Bt * CR * r ^ 2 * s * w)) := by ring
        _ ≤ (Fintype.card n : ℝ) * ((1 * a) * (Bt * CR * r ^ 2 * s * w)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul ht1 hxa hx0 zero_le_one) hW0) (Nat.cast_nonneg _)
        _ = _ := by ring
    exact (add_le_add e1 (add_le_add e2 e3)).trans_eq (by ring)
  -- the kernel `g` of `R′(Z)`: a field of size `(-3)`
  obtain ⟨g, hg, hgb⟩ := Matrix.exists_forall_eq_sum_trace_mul_and_norm_le _
    (fun l ↦ ‖((Fintype.card n : ℂ)⁻¹ • traceCLM n)‖ *
      (CR * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹))
    (fun l ↦ mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hCR0 (sq_nonneg r)) (hsl l)))
    (fun l u ↦ (hbR l u).trans_eq (mul_assoc _ _ _).symm)
  -- `ℓ` on one link
  have hlink : ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : Matrix n n ℂ),
      ‖ℓ (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
        (Cq + CR + Fintype.card n * Bt * CR * a) * r ^ 2 *
          (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    intro l u
    have h1 := hbq l u
    have h2 := hbR l u
    have h3 := H₂ ϱ ((le_max_right _ _).trans hϱ) (Matrix n n ℂ) N K Mc Ω hΩ o ho ho' D A' K₄ hK₄
      hw0 g (‖((Fintype.card n : ℂ)⁻¹ • traceCLM n)‖ * (CR * r ^ 2))
      (mul_nonneg (norm_nonneg _) (mul_nonneg hCR0 (sq_nonneg r)))
      (fun l' ↦ (hgb l').trans_eq (mul_assoc _ _ _).symm) l u
    rw [← hBt] at h3
    have h4 := (norm_sum_trace_mul_le_card_mul _ g).trans
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (Fintype.card n)))
    rw [hform, ScaledSup.toFun_ofFun, map_sub, hg (ScaledSup.toFun (towerFlatVariationalH
      (Matrix n n ℂ) L K N Ω o (fderiv ℂ D A' (ScaledSup.ofFun _ (Pi.single l u)))))]
    refine (norm_sub_le _ _).trans ((add_le_add h1 ((norm_sub_le _ _).trans
      (add_le_add h2 h4))).trans ?_)
    exact key _ _ _ _ (norm_nonneg _) hτ1 (norm_nonneg _) hAa
      (pow_le_pow_left₀ (norm_nonneg _) hr 2) (hsl l) (norm_nonneg u)
  obtain ⟨f, hf, hfb⟩ := Matrix.exists_forall_eq_sum_trace_mul_and_norm_le
    (ℓ ∘L ((ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)).symm :
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) →L[ℂ]
        ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)))
    (fun l ↦ (Cq + CR + Fintype.card n * Bt * CR * a) * r ^ 2 *
      (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹)
    (fun l ↦ mul_nonneg (mul_nonneg (by positivity) (sq_nonneg r)) (hsl l))
    (fun l u ↦ hlink l u)
  exact ⟨ℓ, f, hℓ, fun v ↦ hf (ScaledSup.toFun v), hfb⟩

open Classical in
/-- **CMP 102b (97) for every chart: `|δV/δA′| < C₄ ε₃² (L^j η)^{-3}` on `Ω_j`** (Proposition 4,
D.md:159–161). At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form
is owed; uniformity in `N`, `K`, `Ω` is not asserted here: the chart constants are bound after the
tower. WEAKER THAN THE PRINT IN THE CONSTANTS: S4 COMPILED AT A FIXED GROUP (a READING); PART
against "depend on d and L only" (the constant of
`exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_of_rate`). A REDUCTION to the same premises
(`hKΔ`, `hH`, T1, `hw0`). With the hypotheses and the constants of that statement, for every `j ≤ K`
and every link `b` with base point in `Ω_j`: `‖f(b)‖ ≤ (C_q + C_R + n B_t C_R a) r² (L^j)^{-3}`
(`ℓ(b) ≥ L^j` there, `Multiscale.pow_le_layerScale_of_mem`; `η = 1`, `ε₃ ↦ r`, the print's strict
`<` read as `≤` with `r ≥ ‖A′‖`). PART (the bonds of `Ω_j` whose base point lies in `Ω_j`), not a
READING: the print defines the bonds of `Ω_j` as the links with at least one end point in `Ω_j`
(Introduction.md:13); the end-point form is
`exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow_endpoint_of_rate`. -/
theorem exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow_of_rate [Nonempty ι]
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
    ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →
          (j : Fin (K + 1)) → retainedBonds L N K Ω j → (Matrix n n ℂ)) (ρc M η : ℝ),
        IsLayeredChart Φ (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) ρc M η →
      ∀ D : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → (Matrix n n ℂ),
        D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) →
      ∀ (A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (K₄ : ℝ), 0 ≤ K₄ →
        ‖A'‖ < min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
        (∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : Matrix n n ℂ) (j : Fin (K + 1))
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
        ∀ Bt Cq CR : ℝ,
        Bt = B₀ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
          Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
          ((L : ℝ) ^ (Fintype.card ι + 4) *
            (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) →
        Cq = 2 * (24 * M / ρc ^ 2) * (B₆ + 8 * Fintype.card ι * η) + Bp +
          Bp * (η * (2 * (24 * M / ρc ^ 2))) * a →
        CR = 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + Bc * a) ^ 2 *
            (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4) +
            48 * (Fintype.card ι : ℝ) * (1 + Bc * a) ^ 2 * (L : ℝ) ^ 2 +
          ((64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + Bq * a) * L) ^ 3 *
            Real.exp (4 * ((1 + Bq * a) * a * L)) * a) →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ,
        ∃ f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
          HasFDerivAt (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (D B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          (∀ v, ℓ v = ∑ b, (ScaledSup.toFun v b * f b).trace) ∧
          ∀ j ≤ K, ∀ b : LatticeLink (ι → ZMod (towerSize L N K)) ι, b.site ∈ Ω j →
            ‖f b‖ ≤ (Cq + CR + Fintype.card n * Bt * CR * a) * r ^ 2 *
              (((L : ℝ) ^ j) ^ 3)⁻¹ := by
  obtain ⟨BHc, hBHc, BHq, hBHq, B₆, hB₆, ϱ₀, H⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_of_rate (ι := ι) (L := L) (n := n) hL hB₁
      hδ₁ hKΔ hB₀ hδ₀ hH hδ
  refine ⟨BHc, hBHc, BHq, hBHq, B₆, hB₆, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' Φ ρc M η
    hch D hD A' K₄ hK₄ hA' hw0 Bp hBp a Bc Bq ha hBc hBq Bt Cq CR hBt hCq hCR r hr hgrad ↦ ?_⟩
  obtain ⟨ℓ, f, hℓ, hf, hfb⟩ := H ϱ hϱ N K Mc Ω hΩ o ho ho' Φ ρc M η hch D hD A' K₄ hK₄ hA' hw0
    Bp hBp a Bc Bq ha hBc hBq Bt Cq CR hBt hCq hCR r hr hgrad
  refine ⟨ℓ, f, hℓ, hf, fun j hj b hb ↦ (hfb b).trans ?_⟩
  have hs : 0 < (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ :=
    inv_pos.2 (pow_pos (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K)
      (Ω := Ω) b.site) 3)
  have h0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hfb b)) hs
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)) j
  have hle := Multiscale.pow_le_layerScale_of_mem (by omega : 1 ≤ L) hj hb
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hLj 3) (pow_le_pow_left₀ hLj.le hle 3)) h0

end Matrix

end LatticeGauge
