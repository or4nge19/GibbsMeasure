/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGauge
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernel

/-!
# Pointwise bounds of `G'(U)` with the average of gauge transformations

T. Bałaban, CMP 99 (1985) (3.42), first two bounds, under the regularity condition (3.35)
(Corollaries 3.5–3.6), for the operator `G'(U)` with the averaging `Q'(U)` of CMP 99 (3.19): the
linear part of the average of gauge transformations of CMP 98 (78)–(80)
(`LatticeGauge.Multiscale.gaugeAverageKernel`), on the finest torus `(ℤ/L^K N)^ι` of the tower
(`exists_norm_inv_multiscaleOperator_gaugeAverage_le`). The averaging is an averaging kernel
within `C_d ε₀` of the axial cell sum when the plaquettes near the corners are within
`ε₀ ℓ(c)^{-2}` of `1` (`isAveragingKernel_gaugeAverageKernel`), with a cell lower bound at least a
fixed `γ₁ > 0` for `ε₀` small (`isCellAverage_gaugeAverageKernel`, `IsCellAverage.mono`), so the
bounds of `LatticeGauge.Multiscale.MultiscaleGauge` apply with `δ = C_d ε₀`.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

section Mono

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

omit [DecidableEq κ] in
/-- **An averaging of the cells is one for every smaller lower bound.** -/
theorem IsCellAverage.mono {γ γ' : ℝ} (h : IsCellAverage L k Ω U Q a γ) (hγ : γ' ≤ γ) :
    IsCellAverage L k Ω U Q a γ' :=
  ⟨h.supp, h.norm_apply_le, fun v c hc ↦ le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hγ (by positivity)) (sum_nonneg fun _ _ ↦ by positivity))
    (h.cell v c hc)⟩

end Mono

section GaugeAverage

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- The constant `C_d = 2 d (d + 4 π (d + 1)²)` of the distance of the gauge average from the
axial cell sum. -/
noncomputable abbrev gaugeAverageConst (d : ℕ) : ℝ :=
  2 * d * (d + 4 * Real.pi * (d + 1) ^ 2)

/-- **The first two bounds of (3.42) for `G'(U)` with the average of gauge transformations**
under the regularity condition (3.35) (T. Bałaban, CMP 99 (1985) (3.19), (3.42),
Corollaries 3.5–3.6). For odd `L ≥ 3` and `a > 0` there are `B`, `δ' > 0`, `ϱ₀`, `α₀ > 0` and
`ε₁ > 0` such that on the finest torus `(ℤ/L^K N)^ι` of the tower, `2 ((2 d + 3) L + 1) ≤ L N`,
for every multiscale geometry of depth `k ≤ K` separated by `ϱ₀` and every gauge field whose
plaquettes within `4 (d + 1) L ℓ(c)` of each corner `c` are within `ε₀ ℓ(c)^{-2}` of `1`,
`ε₀ ≤ ε₁`, and which near each site `x`, in some gauge, has its links within `3 R₀ ℓ(x)` within
`α ℓ(x)⁻¹` of `1` and its divergence there within `α ℓ(x)⁻²` of `0`, `α + C_d ε₀ ≤ α₀`, the
operator `G'(U)` with the gauge average satisfies `‖(G'(U) f)(x)‖ ≤ B ℓ(x)² e^{-δ' ρ(x)} m₀` and
`‖(D_U G'(U) f)(x, μ)‖ ≤ B ℓ(x) e^{-δ' ρ(x)} m₀` for `f` on the cell of a corner `c`,
`‖f‖ ≤ m₀`. -/
theorem exists_norm_inv_multiscaleOperator_gaugeAverage_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ' ϱ₀ α₀ ε₁ : ℝ, 0 ≤ B ∧ 0 < δ' ∧ 0 < α₀ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε₀ : ℝ), 0 ≤ ε₀ → ε₀ ≤ ε₁ →
      (∀ c, layerCorner L k Ω c = c →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε₀ / layerScale L k Ω c ^ 2) →
      ∀ α : ℝ, 0 ≤ α → α + gaugeAverageConst (Fintype.card ι) * ε₀ ≤ α₀ →
      (∀ x : ι → ZMod (towerSize L N K), ∃ g : (ι → ZMod (towerSize L N K)) →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
        (f : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField f y‖ ≤ m₀) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField ((multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K o k Ω U)) a)⁻¹ *ᵥ f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ ((multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K o k Ω U)) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  set d := Fintype.card ι
  set mm := min (2 / (d : ℝ)) a
  have hd : (0 : ℝ) < d := by exact_mod_cast Fintype.card_pos
  have hmm : 0 < mm := lt_min (by positivity) ha
  set γ₁ := cellBound d (1 / 2) a 0 / 4
  have hγ₁ : 0 < γ₁ := div_pos (cellBound_one_pos ha) (by norm_num)
  obtain ⟨B, δ', ϱ₀, α₀, hB, hδ', hα₀, hmain⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le ι κ hL hLo ha hγ₁
  set Cd := gaugeAverageConst d
  have hCd : 0 ≤ Cd := by simp only [Cd, gaugeAverageConst]; positivity
  set κ' := Real.pi * (d + 1) * (2 * d + 3)
  set ε₁ := min (min 1 (mm / (8 * (d ^ 3 + a * Cd ^ 2 + 1)))) (1 / (3 * (432 * κ' ^ 2)))
  have hε₁ : 0 < ε₁ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  refine ⟨B, δ', ϱ₀, α₀, ε₁, hB, hδ', hα₀, hε₁, fun N K _ k Ω hgeom hkK hN hsep o ho ho' U ε₀ hε₀
    hε₀1 hU α hα hαδ hloc c hc f m₀ hfc hm x ↦ ?_⟩
  have hε1 : ε₀ ≤ 1 := hε₀1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε₀ ≤ mm / (8 * (d ^ 3 + a * Cd ^ 2 + 1)) :=
    hε₀1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε₀ ≤ 1 / (3 * (432 * κ' ^ 2)) := hε₀1.trans (min_le_right _ _)
  have hC : 432 * (Real.pi * (d + 1) * (2 * d + 3)) ^ 2 * ε₀ ≤ 1 / 3 := by
    have hκ : 0 < 432 * κ' ^ 2 := by positivity
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (432 * κ' ^ 2))] at hε3
    simp only [κ'] at hε3 ⊢
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  have hM := isAveragingKernel_gaugeAverageKernel hgeom hkK hL hN ho ho' hε₀ hC hU
  have hQ := isCellAverage_gaugeAverageKernel hgeom hkK hL hN ho ho' hε₀ hC hU
    (θ := 1 / 2) (by norm_num) (by norm_num) ha.le
  have hγ : γ₁ ≤ cellBound d (1 / 2) a ε₀ / 2 - a * (Cd * ε₀) ^ 2 := by
    have hsq : ε₀ ^ 2 ≤ ε₀ := by nlinarith
    have h2 : ε₀ ^ 2 * (d ^ 3 + a * Cd ^ 2 + 1) ≤ mm / 8 := by
      have := mul_le_mul_of_nonneg_right (hsq.trans hε2) (by positivity :
        (0 : ℝ) ≤ 8 * (d ^ 3 + a * Cd ^ 2 + 1))
      rw [div_mul_cancel₀ _ (by positivity)] at this
      nlinarith
    have h4 : 0 ≤ (d : ℝ) ^ 3 * ε₀ ^ 2 := by positivity
    have h5 : 0 ≤ ε₀ ^ 2 := sq_nonneg _
    have key : (d : ℝ) ^ 3 * ε₀ ^ 2 / 2 + a * (Cd * ε₀) ^ 2 ≤ mm / 8 := by
      rw [mul_pow]
      nlinarith
    calc γ₁ = mm / 8 := by simp only [γ₁, cellBound, mm]; ring
      _ ≤ mm / 4 - ((d : ℝ) ^ 3 * ε₀ ^ 2 / 2 + a * (Cd * ε₀) ^ 2) := by linarith
      _ = cellBound d (1 / 2) a ε₀ / 2 - a * (Cd * ε₀) ^ 2 := by
          simp only [cellBound, mm]; ring
  exact hmain (towerSize L N K) k Ω hgeom hsep o ho ho' U _ (Cd * ε₀) hM
    (mul_nonneg hCd hε₀) (hQ.mono hγ) α hα hαδ hloc c hc f m₀ hfc hm x

end GaugeAverage

end LatticeGauge.Multiscale
