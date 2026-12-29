/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeHeat
public import GibbsMeasure.Model.LatticeGauge.TorusCutoffHeat
public import GibbsMeasure.Model.LatticeGauge.CovariantStep

/-!
# Local heat estimates for the covariant scalar equation

The actual equation `multiscaleOperatorW U Q W u = f` gives value and covariant-gradient
bounds from local energies, source values, and the cell mass. Only link smallness and its
divergence enter the perturbation; no derivative of the source or averaging kernel is used.
`MultiscaleGauge.localNorm_le_of_torusCutoff` supplies weighted absorption. The periodic scalar
O-3 / (44.5) endpoint is proved in `MultiscaleGaugeLandau`; its Dirichlet counterpart remains
rs17 O-7. The mixed cutoff equation below is needed only on the cutoff support.
-/

@[expose] public section

open Finset Matrix LatticeResolvent

namespace LatticeGauge.Multiscale

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- A parity-free interior estimate for the actual covariant scalar equation. Local energies
are measured on the displayed enlarged ball. The coefficients retain the exact heat-row
constants and scale powers; the final `α A` converts the flat output difference to `D_U u`. -/
theorem norm_and_norm_torusDiffMatrix_le_of_torusCutoff
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (W : (ι → ZMod n) → ℝ) {u f : (ι → ZMod n) × κ → ℂ}
    (hu : multiscaleOperatorW U Q W *ᵥ u = f) (x : ι → ZMod n)
    {α β A B F V : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hU : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖(U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hdiv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖divergence (Pi.single · 1) (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) z‖ ≤ β)
    (hv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField u z‖ ≤ A)
    (hDv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ≤ B)
    (hf : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField f z‖ ≤ F)
    (hmass : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) z‖ ≤ V) :
    let d := Fintype.card ι
    let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ))
    let E₀ := Real.sqrt (∑ z ∈ P, ‖euclideanField u z‖ ^ 2)
    let E₁ := Real.sqrt (∑ μ, ∑ z ∈ P, ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ^ 2)
    let S := F + V + β * A + 2 * d * α * B + 3 * d * α ^ 2 * A
    let J := (2 * d / (m : ℝ) ^ 2) * E₀ + 2 * d / m * (E₁ + α * E₀)
    ‖euclideanField u x‖ ≤ Real.sqrt (5 ^ d / (m : ℝ) ^ d) * E₀ + (m : ℝ) ^ 2 * S +
      Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) * J ∧
    ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
      Real.sqrt (15 * 20 ^ d / (m : ℝ) ^ (d + 2)) * E₀ + 2 * m * S +
      Real.sqrt (444 * (d + 2).factorial * 320 ^ d * (m : ℝ) ^ 4 /
        (m : ℝ) ^ (d + 2)) * J + α * A := by
  let d := Fintype.card ι
  let χ := torusCutoff m (3 * m) x
  let φ := euclideanField u
  let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ))
  let P₀ := univ.filter (fun z ↦ torusDist x z ≤ (4 * d + 2) * (m : ℝ))
  let E₀ := Real.sqrt (∑ z ∈ P, ‖φ z‖ ^ 2)
  let E₁ := Real.sqrt (∑ μ, ∑ z ∈ P, ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ^ 2)
  let S := F + V + β * A + 2 * d * α * B + 3 * d * α ^ 2 * A
  let J := (2 * d / (m : ℝ) ^ 2) * E₀ + 2 * d / m * (E₁ + α * E₀)
  change ‖φ x‖ ≤ Real.sqrt (5 ^ d / (m : ℝ) ^ d) * E₀ + (m : ℝ) ^ 2 * S +
    Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) * J ∧
    ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
      Real.sqrt (15 * 20 ^ d / (m : ℝ) ^ (d + 2)) * E₀ + 2 * m * S +
      Real.sqrt (444 * (d + 2).factorial * 320 ^ d * (m : ℝ) ^ 4 /
        (m : ℝ) ^ (d + 2)) * J + α * A
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hχ (z : ι → ZMod n) : |χ z| ≤ 1 := by
    rw [abs_of_nonneg (torusCutoff_nonneg _ _ _ _)]
    exact torusCutoff_le_one hm _ _ _
  have hcut (z : ι → ZMod n) (hz : χ z ≠ 0) : torusDist x z ≤ 4 * d * m := by
    have hs := torusDist_le_of_torusCutoff_ne_zero hz
    have hc : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    push_cast at hs
    rw [hc] at hs
    have hd : (0 : ℝ) ≤ d := by positivity
    nlinarith
  have hplus (z : ι → ZMod n) (μ : ι) :
      torusDist x (z + Pi.single μ 1) ≤ torusDist x z + 1 :=
    (torusDist_triangle x z (z + Pi.single μ 1)).trans
      (add_le_add le_rfl (torusDist_add_single_le z μ))
  have hminus (z : ι → ZMod n) (μ : ι) :
      torusDist x (z - Pi.single μ 1) ≤ torusDist x z + 1 := by
    have hs := torusDist_add_single_le (M := n) (z - Pi.single μ 1) μ
    rw [sub_add_cancel, torusDist_comm] at hs
    exact (torusDist_triangle x z (z - Pi.single μ 1)).trans
      (add_le_add le_rfl hs)
  have hsource : ‖χ • latticeLaplacianCLM 𝔼 (Pi.single · 1) 1 φ‖ ≤ S := by
    apply norm_cutoff_smul_latticeLaplacianCLM_le_of_multiscaleOperatorW
      U Q W χ hu hα hβ hA hB hF hV hχ
    · intro z hz μ
      have hz' := hcut z hz
      exact ⟨hU z (by dsimp only [d] at hz' ⊢; nlinarith) μ,
        hU (z - Pi.single μ 1) (by have := hminus z μ; dsimp only [d] at *; nlinarith) μ⟩
    · intro z hz
      exact hdiv z (by have := hcut z hz; dsimp only [d] at *; nlinarith)
    · intro z hz
      exact hv z (by have := hcut z hz; dsimp only [d] at *; nlinarith)
    · intro z hz μ
      constructor
      · exact hv _ (by have := hcut z hz; have := hplus z μ; dsimp only [d] at *; nlinarith)
      · exact hv _ (by have := hcut z hz; have := hminus z μ; dsimp only [d] at *; nlinarith)
    · intro z hz μ
      constructor
      · exact hDv z (by have := hcut z hz; dsimp only [d] at *; nlinarith) μ
      · exact hDv _ (by
          have := hcut z hz
          have := hminus z μ
          dsimp only [d] at *
          nlinarith) μ
    · intro z hz
      exact hf z (by have := hcut z hz; dsimp only [d] at *; nlinarith)
    · intro z hz
      exact hmass z (by have := hcut z hz; dsimp only [d] at *; nlinarith)
  have hsub : P₀ ⊆ P := by
    intro z hz
    exact mem_filter.2 ⟨mem_univ _, by have := (mem_filter.1 hz).2; nlinarith⟩
  have hvalue : Real.sqrt (∑ z ∈ P₀, ‖φ z‖ ^ 2) ≤ E₀ :=
    Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
  have hχE : Real.sqrt (∑ z, ‖(χ • φ) z‖ ^ 2) ≤ E₀ := by
    have heq : ∑ z, ‖(χ • φ) z‖ ^ 2 = ∑ z ∈ P, ‖(χ • φ) z‖ ^ 2 := by
      symm
      apply sum_subset (subset_univ P)
      intro z _ hz
      have hzero : χ z = 0 := by
        by_contra hn
        apply hz
        exact mem_filter.2 ⟨mem_univ _, by have := hcut z hn; nlinarith⟩
      simp only [Pi.smul_apply', hzero, zero_smul, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [heq]
    apply Real.sqrt_le_sqrt
    refine sum_le_sum fun z _ ↦ ?_
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hχ z) (norm_nonneg _)).trans_eq (one_mul _)
  have hflat (μ : ι) : Real.sqrt (∑ z ∈ P₀,
      ‖latticeDerivCLM 𝔼 (Pi.single · 1) 1 μ φ z‖ ^ 2) ≤ E₁ + α * E₀ := by
    have hstep := sqrt_sum_norm_sq_latticeDerivCLM_le_of_covariantDiff
      (Pi.single · 1) U u P₀ μ hα (fun z hz ↦ hU z (mem_filter.1 (hsub hz)).2 μ)
    refine hstep.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hα))
    · apply Real.sqrt_le_sqrt
      exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
        (single_le_sum (f := fun ν : ι ↦ ∑ z ∈ P,
            ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, ν)‖ ^ 2)
          (fun ν (_ : ν ∈ univ) ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ μ))
    · apply Real.sqrt_le_sqrt
      apply sum_le_sum_of_injOn (fun z ↦ z + Pi.single μ 1)
        (fun _ _ _ _ h ↦ add_right_cancel h)
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
        exact mem_filter.2 ⟨mem_univ _, by
          have := (mem_filter.1 hy).2
          have := hplus y μ
          nlinarith⟩
      · intro z _
        exact le_rfl
      · intro z _ _
        exact sq_nonneg _
  have hJ : (2 * d / (m : ℝ) ^ 2) * Real.sqrt (∑ z ∈ P₀, ‖φ z‖ ^ 2) +
      2 / m * ∑ μ, Real.sqrt (∑ z ∈ P₀,
        ‖latticeDerivCLM 𝔼 (Pi.single · 1) 1 μ φ z‖ ^ 2) ≤ J := by
    have hsum := sum_le_sum (fun μ (_ : μ ∈ univ) ↦ hflat μ)
    rw [sum_const, card_univ, nsmul_eq_mul] at hsum
    dsimp only [J]
    calc
      _ ≤ (2 * d / (m : ℝ) ^ 2) * E₀ + 2 / m * (d * (E₁ + α * E₀)) := by
        gcongr
      _ = _ := by ring
  obtain ⟨hval, hgrad⟩ := norm_and_norm_latticeDerivCLM_le_of_torusCutoff hm hmn φ x
  constructor
  · exact hval.trans (by gcongr)
  · intro μ
    have hdiff : euclideanField (torusDiffMatrix U *ᵥ u) (x, μ) =
        (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField u (x + Pi.single μ 1)) -
          euclideanField u x := by
      ext i
      simp only [euclideanField, covariantDiffMatrix_mulVec, ite_true]
    have heq : euclideanField (torusDiffMatrix U *ᵥ u) (x, μ) =
        latticeDerivCLM 𝔼 (Pi.single · 1) 1 μ φ x +
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (φ (x + Pi.single μ 1)) := by
      rw [hdiff, latticeDerivCLM_apply, inv_one, one_smul, _root_.sub_apply, one_apply_eq_self]
      dsimp only [φ]
      abel
    have hxplus : torusDist x (x + Pi.single μ 1) ≤
        (4 * Fintype.card ι + 4) * (m : ℝ) := by
      have := hplus x μ
      rw [torusDist_self] at this
      nlinarith
    have hrest : ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (φ (x + Pi.single μ 1))‖ ≤ α * A := by
      exact (ContinuousLinearMap.le_opNorm
        ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (φ (x + Pi.single μ 1))).trans
        (mul_le_mul (hU x (by rw [torusDist_self]; positivity) μ)
          (hv (x + Pi.single μ 1) hxplus) (norm_nonneg _) hα)
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add ((hgrad μ).trans (by gcongr)) hrest)

/-- Scale cancellation in the covariant interior estimate. The patch energies retain the
cell-volume factor, which cancels against the heat rows before any weighted supremum is taken. -/
theorem norm_and_norm_torusDiffMatrix_le_of_scaled_torusCutoff
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (W : (ι → ZMod n) → ℝ) {u f : (ι → ZMod n) × κ → ℂ}
    (hu : multiscaleOperatorW U Q W *ᵥ u = f) (x : ι → ZMod n)
    {α A F V K : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hA : 0 ≤ A)
    (hF : 0 ≤ F) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hU : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖(U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α / m)
    (hdiv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖divergence (Pi.single · 1) (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) z‖ ≤ α / (m : ℝ) ^ 2)
    (hv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField u z‖ ≤ (m : ℝ) ^ 2 * A)
    (hDv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ≤ m * A)
    (hf : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField f z‖ ≤ F)
    (hmass : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) z‖ ≤ V)
    (hE₀ : Real.sqrt (∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ)),
        ‖euclideanField u z‖ ^ 2) ≤ K * (m : ℝ) ^ 2 *
          Real.sqrt ((m : ℝ) ^ Fintype.card ι))
    (hE₁ : Real.sqrt (∑ μ, ∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ)),
        ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ^ 2) ≤ K * m *
          Real.sqrt ((m : ℝ) ^ Fintype.card ι)) :
    let d := Fintype.card ι
    let S := F + V + (1 + 5 * d) * α * A
    ‖euclideanField u x‖ ≤ (m : ℝ) ^ 2 *
        ((Real.sqrt (5 ^ d) + 6 * d * Real.sqrt (d.factorial * 160 ^ d)) * K + S) ∧
      ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤ m *
        ((Real.sqrt (15 * 20 ^ d) +
          6 * d * Real.sqrt (444 * (d + 2).factorial * 320 ^ d)) * K + 2 * S + α * A) := by
  let d := Fintype.card ι
  let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ))
  let E₀ := Real.sqrt (∑ z ∈ P, ‖euclideanField u z‖ ^ 2)
  let E₁ := Real.sqrt (∑ μ, ∑ z ∈ P,
    ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ^ 2)
  let s := Real.sqrt ((m : ℝ) ^ d)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < s := by dsimp only [s]; positivity
  have hS : F + V + (α / (m : ℝ) ^ 2) * ((m : ℝ) ^ 2 * A) +
      2 * d * (α / m) * (m * A) + 3 * d * (α / m) ^ 2 * ((m : ℝ) ^ 2 * A) ≤
      F + V + (1 + 5 * d) * α * A := by
    have heq : F + V + (α / (m : ℝ) ^ 2) * ((m : ℝ) ^ 2 * A) +
        2 * d * (α / m) * (m * A) + 3 * d * (α / m) ^ 2 * ((m : ℝ) ^ 2 * A) =
        F + V + (1 + 2 * d) * α * A + 3 * d * α ^ 2 * A := by field_simp; ring
    rw [heq]
    have hsq : α ^ 2 ≤ α := by nlinarith [mul_nonneg hα (sub_nonneg.mpr hα1)]
    have := mul_le_mul_of_nonneg_right hsq
      (show 0 ≤ 3 * (d : ℝ) * A by positivity)
    nlinarith only [this]
  have hJ : 2 * d / (m : ℝ) ^ 2 * E₀ +
      2 * d / m * (E₁ + α / m * E₀) ≤ 6 * d * K * s := by
    calc
      _ ≤ 2 * d / (m : ℝ) ^ 2 * (K * (m : ℝ) ^ 2 * s) +
          2 * d / m * (K * m * s + α / m * (K * (m : ℝ) ^ 2 * s)) := by
            gcongr
      _ = (2 * d + 2 * d * (1 + α)) * K * s := by field_simp
      _ ≤ _ := by
        have hprod := mul_nonneg (show 0 ≤ 2 * (d : ℝ) * K * s by positivity)
          (sub_nonneg.mpr hα1)
        nlinarith only [hprod]
  have hs₀ (r : ℝ) (hr : 0 ≤ r) :
      Real.sqrt (r / (m : ℝ) ^ d) = Real.sqrt r / s := Real.sqrt_div hr _
  have hs₂ (r : ℝ) (hr : 0 ≤ r) :
      Real.sqrt (r * (m : ℝ) ^ 4 / (m : ℝ) ^ d) = Real.sqrt r * (m : ℝ) ^ 2 / s := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hr,
      show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have ht₀ (r : ℝ) (hr : 0 ≤ r) :
      Real.sqrt (r / (m : ℝ) ^ (d + 2)) = Real.sqrt r / (s * m) := by
    rw [Real.sqrt_div hr, pow_add, Real.sqrt_mul (by positivity), Real.sqrt_sq hmpos.le]
  have ht₂ (r : ℝ) (hr : 0 ≤ r) :
      Real.sqrt (r * (m : ℝ) ^ 4 / (m : ℝ) ^ (d + 2)) =
        Real.sqrt r * (m : ℝ) ^ 2 / (s * m) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hr,
      show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
      pow_add, Real.sqrt_mul (by positivity), Real.sqrt_sq hmpos.le]
  obtain ⟨h₀, h₁⟩ := norm_and_norm_torusDiffMatrix_le_of_torusCutoff hm hmn U Q W hu x
    (show 0 ≤ α / m by positivity) (show 0 ≤ α / (m : ℝ) ^ 2 by positivity)
    (show 0 ≤ (m : ℝ) ^ 2 * A by positivity) (show 0 ≤ m * A by positivity)
    hF hV hU hdiv hv hDv hf hmass
  refine ⟨h₀.trans ?_, fun μ ↦ (h₁ μ).trans ?_⟩
  · calc
      _ ≤ Real.sqrt (5 ^ d / (m : ℝ) ^ d) * (K * (m : ℝ) ^ 2 * s) +
          (m : ℝ) ^ 2 * (F + V + (1 + 5 * d) * α * A) +
          Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) *
            (6 * d * K * s) := by gcongr
      _ = _ := by rw [hs₀ _ (by positivity), hs₂ _ (by positivity)]; field_simp; ring
  · calc
      _ ≤ Real.sqrt (15 * 20 ^ d / (m : ℝ) ^ (d + 2)) * (K * (m : ℝ) ^ 2 * s) +
          2 * m * (F + V + (1 + 5 * d) * α * A) +
          Real.sqrt (444 * (d + 2).factorial * 320 ^ d * (m : ℝ) ^ 4 /
            (m : ℝ) ^ (d + 2)) * (6 * d * K * s) + α / m * ((m : ℝ) ^ 2 * A) := by
              gcongr
      _ = _ := by rw [ht₀ _ (by positivity), ht₂ _ (by positivity)]; field_simp; ring


end LatticeGauge.Multiscale

namespace LatticeGauge.Multiscale

/-- The mixed cutoff heat estimate needs the equation only where its cutoff is nonzero.
This local equation form permits Dirichlet solutions on patches contained in their domain;
it imposes no extension condition on the source or its curl. -/
theorem norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_of_local_eq
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (W : (ι → ZMod n) → ℝ) (u : (ι → ZMod n) × κ → ℂ)
    (h : ((ι → ZMod n) × ι) × κ → ℂ)
    (x : ι → ZMod n)
    (hu : ∀ z, torusCutoff m (3 * m) x z ≠ 0 →
      euclideanField (multiscaleOperatorW U Q W *ᵥ u) z =
        euclideanField ((torusDiffMatrix U)ᴴ *ᵥ h) z) :
    let d := Fintype.card ι
    let e : ι → ι → ZMod n := fun μ ↦ Pi.single μ 1
    let φ := euclideanField u
    let χ := torusCutoff m (3 * m) x
    let Δ := latticeLaplacianCLM (EuclideanSpace ℂ κ) e 1
    let h₀ := fun c : CubicalCell (ι → ZMod n) ι 1 ↦
      euclideanField h (CubicalCell.linkEquiv.symm c)
    let v := fun c : CubicalCell (ι → ZMod n) ι 1 ↦ χ c.site • h₀ c
    let f := (fun z ↦ ∑ μ,
      (star (U ⟨z - e μ, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1)
        (euclideanField h (z - e μ, μ))) -
      euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) -
      (euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ u) - Δ φ)
    let J := Δ (χ • φ) - χ • Δ φ +
      χ • (fun z ↦ CubicalCochain.codiff e 0 h₀ (CubicalCell.vertexEquiv z)) -
        (fun z ↦ CubicalCochain.codiff e 0 v (CubicalCell.vertexEquiv z))
    let A := Real.sqrt (∑ z, ‖(χ • φ) z‖ ^ 2)
    let B := Real.sqrt (∑ z, ‖J z‖ ^ 2)
    ‖euclideanField u x‖ ≤ Real.sqrt (5 ^ d / (m : ℝ) ^ d) * A + 4 * d * m * ‖v‖ +
      (m : ℝ) ^ 2 * ‖χ • f‖ +
      Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) * B ∧
    ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
      Real.sqrt (15 * 20 ^ d / (m : ℝ) ^ (d + 2)) * A +
      (2 * ‖v‖ + 4 * (d - 1 : ℕ) * m * ‖CubicalCochain.coboundary e 1 v‖) +
      2 * m * ‖χ • f‖ +
      Real.sqrt (444 * (d + 2).factorial * 320 ^ d * (m : ℝ) ^ 4 /
        (m : ℝ) ^ (d + 2)) * B +
      ‖((U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1)
        (euclideanField u (x + e μ))‖ := by
  let e : ι → ι → ZMod n := fun μ ↦ Pi.single μ 1
  let φ := euclideanField u
  let Δ := latticeLaplacianCLM (EuclideanSpace ℂ κ) e 1
  let h₀ := fun c : CubicalCell (ι → ZMod n) ι 1 ↦
    euclideanField h (CubicalCell.linkEquiv.symm c)
  let V := euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u)
  let Ψ := euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ u)
  let H : (ι → ZMod n) → EuclideanSpace ℂ κ := fun z ↦ ∑ μ,
    (star (U ⟨z - e μ, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1)
      (euclideanField h (z - e μ, μ))
  let f := H - V - (Ψ - Δ φ)
  have hδ : (fun z ↦ CubicalCochain.codiff e 0 h₀ (CubicalCell.vertexEquiv z)) =
      euclideanField ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *ᵥ h) := by
    funext z
    rw [CubicalCochain.codiff_zero_apply,
      euclideanField_conjTranspose_covariantDiffMatrix_mulVec]
    simp only [h₀, e, Equiv.symm_apply_apply, Pi.one_apply, Submonoid.coe_one,
      _root_.star_one, one_apply_eq_self]
  let χ := torusCutoff m (3 * m) x
  let f' := Δ φ - fun z ↦ CubicalCochain.codiff e 0 h₀ (CubicalCell.vertexEquiv z)
  have hf : Δ φ = (fun z ↦ CubicalCochain.codiff e 0 h₀ (CubicalCell.vertexEquiv z)) + f' := by
    funext z
    dsimp only [f', Pi.add_apply, Pi.sub_apply]
    abel
  have hcut : χ • f' = χ • f := by
    funext z
    by_cases hχ : χ z = 0
    · simp only [Pi.smul_apply', hχ, zero_smul]
    · have heq : euclideanField ((torusDiffMatrix U)ᴴ *ᵥ h) z = Ψ z + V z := by
        calc
          _ = euclideanField (multiscaleOperatorW U Q W *ᵥ u) z := (hu z hχ).symm
          _ = _ := by
            rw [multiscaleOperatorW, add_mulVec]
            ext i
            rfl
      simp only [Pi.smul_apply']
      congr 1
      have hH := euclideanField_conjTranspose_covariantDiffMatrix_sub e U h z
      change _ - _ = H z at hH
      dsimp only [f', f, Pi.sub_apply]
      rw [congrFun hδ z, ← hH, heq]
      abel
  have hest := norm_and_norm_latticeDerivCLM_le_of_torusCutoff_codiff hm hmn φ f' h₀ hf x
  change _ ∧ ∀ μ, _ at hest
  rw [hcut] at hest
  refine ⟨hest.1, fun μ ↦ ?_⟩
  have hdiff : euclideanField (torusDiffMatrix U *ᵥ u) (x, μ) =
      latticeDerivCLM (EuclideanSpace ℂ κ) e 1 μ φ x +
        ((U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1)
          (φ (x + e μ)) := by
    ext i
    simp only [φ, e, euclideanField, covariantDiffMatrix_mulVec, ite_true,
      latticeDerivCLM_apply, inv_one, one_smul, PiLp.add_apply, _root_.sub_apply,
      one_apply_eq_self, PiLp.sub_apply]
    abel
  rw [hdiff]
  exact (norm_add_le _ _).trans (add_le_add (hest.2 μ) le_rfl)

/-- The global-equation specialization of the mixed cutoff heat estimate.
The periodic weighted closure is `exists_mixed_adjointColour_bounds_explicit_of_plaquette`;
the mixed endpoint on every source Dirichlet support remains rs17 O-7. -/
theorem norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (W : (ι → ZMod n) → ℝ) (u : (ι → ZMod n) × κ → ℂ)
    (h : ((ι → ZMod n) × ι) × κ → ℂ)
    (hu : multiscaleOperatorW U Q W *ᵥ u = (torusDiffMatrix U)ᴴ *ᵥ h)
    (x : ι → ZMod n) :
    let d := Fintype.card ι
    let e : ι → ι → ZMod n := fun μ ↦ Pi.single μ 1
    let φ := euclideanField u
    let χ := torusCutoff m (3 * m) x
    let Δ := latticeLaplacianCLM (EuclideanSpace ℂ κ) e 1
    let h₀ := fun c : CubicalCell (ι → ZMod n) ι 1 ↦
      euclideanField h (CubicalCell.linkEquiv.symm c)
    let v := fun c : CubicalCell (ι → ZMod n) ι 1 ↦ χ c.site • h₀ c
    let f := (fun z ↦ ∑ μ,
      (star (U ⟨z - e μ, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1)
        (euclideanField h (z - e μ, μ))) -
      euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) -
      (euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ u) - Δ φ)
    let J := Δ (χ • φ) - χ • Δ φ +
      χ • (fun z ↦ CubicalCochain.codiff e 0 h₀ (CubicalCell.vertexEquiv z)) -
        (fun z ↦ CubicalCochain.codiff e 0 v (CubicalCell.vertexEquiv z))
    let A := Real.sqrt (∑ z, ‖(χ • φ) z‖ ^ 2)
    let B := Real.sqrt (∑ z, ‖J z‖ ^ 2)
    ‖euclideanField u x‖ ≤ Real.sqrt (5 ^ d / (m : ℝ) ^ d) * A + 4 * d * m * ‖v‖ +
      (m : ℝ) ^ 2 * ‖χ • f‖ +
      Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) * B ∧
    ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
      Real.sqrt (15 * 20 ^ d / (m : ℝ) ^ (d + 2)) * A +
      (2 * ‖v‖ + 4 * (d - 1 : ℕ) * m * ‖CubicalCochain.coboundary e 1 v‖) +
      2 * m * ‖χ • f‖ +
      Real.sqrt (444 * (d + 2).factorial * 320 ^ d * (m : ℝ) ^ 4 /
        (m : ℝ) ^ (d + 2)) * B +
      ‖((U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1)
        (euclideanField u (x + e μ))‖ := by
  exact norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_of_local_eq hm hmn U Q W u h x
    (fun z _ ↦ congrArg (fun v ↦ euclideanField v z) hu)

/-- The mixed local-bound estimate needs the equation only on the cutoff support.
This is a reduction step for rs17 O-7; its Dirichlet endpoints remain owed. -/
theorem
    norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_of_local_of_local_eq
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (W : (ι → ZMod n) → ℝ) (u : (ι → ZMod n) × κ → ℂ)
    (h : ((ι → ZMod n) × ι) × κ → ℂ)
    (x : ι → ZMod n)
    (hu : ∀ z, torusCutoff m (3 * m) x z ≠ 0 →
      euclideanField (multiscaleOperatorW U Q W *ᵥ u) z =
        euclideanField ((torusDiffMatrix U)ᴴ *ᵥ h) z) {α β A B H F V : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hU : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖(U ⟨z, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ α)
    (hdiv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖divergence (Pi.single · 1) (fun l ↦
        (U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) z‖ ≤ β)
    (hv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField u z‖ ≤ A)
    (hDv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ≤ B)
    (hh : ∀ c : CubicalCell (ι → ZMod n) ι 1,
      torusDist x c.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField h (CubicalCell.linkEquiv.symm c)‖ ≤ H)
    (hdh : ∀ c : CubicalCell (ι → ZMod n) ι 2,
      torusDist x c.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖CubicalCochain.coboundary (Pi.single · 1) 1
        (fun c ↦ euclideanField h (CubicalCell.linkEquiv.symm c)) c‖ ≤ F)
    (hmass : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) z‖ ≤ V) :
    let d := Fintype.card ι
    let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ))
    let E₀ := Real.sqrt (∑ z ∈ P, ‖euclideanField u z‖ ^ 2)
    let E₁ := Real.sqrt (∑ μ, ∑ z ∈ P,
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ^ 2)
    let Eₕ := ∑ μ, Real.sqrt (∑ z ∈ P, ‖euclideanField h (z, μ)‖ ^ 2)
    let S := d * α * H + V + β * A + 2 * d * α * B + 3 * d * α ^ 2 * A
    let J := (2 * d / (m : ℝ) ^ 2) * E₀ + 2 * d / m * (E₁ + α * E₀) + (m : ℝ)⁻¹ * Eₕ
    ‖euclideanField u x‖ ≤ Real.sqrt (5 ^ d / (m : ℝ) ^ d) * E₀ + 4 * d * m * H +
      (m : ℝ) ^ 2 * S + Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) * J ∧
    ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
      Real.sqrt (15 * 20 ^ d / (m : ℝ) ^ (d + 2)) * E₀ +
      (2 * H + 4 * (d - 1 : ℕ) * m * (F + 2 * (m : ℝ)⁻¹ * H)) + 2 * m * S +
      Real.sqrt (444 * (d + 2).factorial * 320 ^ d * (m : ℝ) ^ 4 /
        (m : ℝ) ^ (d + 2)) * J + α * A := by
  let d := Fintype.card ι
  let χ := torusCutoff m (3 * m) x
  let φ := euclideanField u
  let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ))
  let P₀ := univ.filter (fun z ↦ torusDist x z ≤ (4 * d + 2) * (m : ℝ))
  let E₀ := Real.sqrt (∑ z ∈ P, ‖φ z‖ ^ 2)
  let E₁ := Real.sqrt (∑ μ, ∑ z ∈ P,
    ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ^ 2)
  let Eₕ := ∑ μ, Real.sqrt (∑ z ∈ P, ‖euclideanField h (z, μ)‖ ^ 2)
  let S := d * α * H + V + β * A + 2 * d * α * B + 3 * d * α ^ 2 * A
  let J₀ := (2 * d / (m : ℝ) ^ 2) * E₀ + 2 * d / m * (E₁ + α * E₀)
  let h₀ := fun c : CubicalCell (ι → ZMod n) ι 1 ↦
    euclideanField h (CubicalCell.linkEquiv.symm c)
  let v := fun c : CubicalCell (ι → ZMod n) ι 1 ↦ χ c.site • h₀ c
  let Δ := latticeLaplacianCLM (EuclideanSpace ℂ κ)
    (Pi.single · 1 : ι → ι → ZMod n) 1
  let f := (fun z ↦ ∑ μ,
      (star (U ⟨z - Pi.single μ 1, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1)
        (euclideanField h (z - Pi.single μ 1, μ))) -
    euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) -
    (euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ u) - Δ φ)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hχ (z : ι → ZMod n) : |χ z| ≤ 1 := by
    rw [abs_of_nonneg (torusCutoff_nonneg _ _ _ _)]
    exact torusCutoff_le_one hm _ _ _
  have hcut (z : ι → ZMod n) (hz : χ z ≠ 0) : torusDist x z ≤ 4 * d * m := by
    have hs := torusDist_le_of_torusCutoff_ne_zero hz
    have hc : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    push_cast at hs
    rw [hc] at hs
    have hd : (0 : ℝ) ≤ d := by positivity
    nlinarith
  have hplus (z : ι → ZMod n) (μ : ι) :
      torusDist x (z + Pi.single μ 1) ≤ torusDist x z + 1 :=
    (torusDist_triangle x z (z + Pi.single μ 1)).trans
      (add_le_add le_rfl (torusDist_add_single_le z μ))
  have hminus (z : ι → ZMod n) (μ : ι) :
      torusDist x (z - Pi.single μ 1) ≤ torusDist x z + 1 := by
    have hs := torusDist_add_single_le (M := n) (z - Pi.single μ 1) μ
    rw [sub_add_cancel, torusDist_comm] at hs
    exact (torusDist_triangle x z (z - Pi.single μ 1)).trans
      (add_le_add le_rfl hs)
  have hlink (z : ι → ZMod n)
      (hz : torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ)) (μ : ι) :
      ‖euclideanField h (z, μ)‖ ≤ H := by
    simpa only [Equiv.symm_apply_apply] using hh (CubicalCell.linkEquiv (z, μ))
      (by simpa only [CubicalCell.linkEquiv_apply] using hz)
  have hsource : ‖χ • f‖ ≤ S := by
    have hf : f =
        euclideanField ((torusDiffMatrix U)ᴴ *ᵥ h) -
        euclideanField ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *ᵥ h) -
        euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) -
        (euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ u) - Δ φ) := by
      funext z
      simp only [f, Pi.sub_apply]
      rw [euclideanField_conjTranspose_covariantDiffMatrix_sub]
    rw [hf]
    apply norm_cutoff_smul_conjTranspose_residual_le (Pi.single · 1) U Q W χ u h
      hα hβ hA hB hH hV hχ
    · intro z hz μ
      have hz' := hcut z hz
      exact ⟨hU z (by dsimp only [d] at hz' ⊢; nlinarith) μ,
        hU (z - Pi.single μ 1) (by have := hminus z μ; dsimp only [d] at *; nlinarith) μ⟩
    · intro z hz
      exact hdiv z (by have := hcut z hz; dsimp only [d] at *; nlinarith)
    · intro z hz
      exact hv z (by have := hcut z hz; dsimp only [d] at *; nlinarith)
    · intro z hz μ
      constructor
      · exact hv _ (by have := hcut z hz; have := hplus z μ; dsimp only [d] at *; nlinarith)
      · exact hv _ (by have := hcut z hz; have := hminus z μ; dsimp only [d] at *; nlinarith)
    · intro z hz μ
      constructor
      · exact hDv z (by have := hcut z hz; dsimp only [d] at *; nlinarith) μ
      · exact hDv _ (by
          have := hcut z hz
          have := hminus z μ
          dsimp only [d] at *
          nlinarith) μ
    · intro z hz μ
      exact hlink _ (by have := hcut z hz; have := hminus z μ; dsimp only [d] at *; nlinarith) μ
    · intro z hz
      exact hmass z (by have := hcut z hz; dsimp only [d] at *; nlinarith)
  have hsub : P₀ ⊆ P := by
    intro z hz
    exact mem_filter.2 ⟨mem_univ _, by have := (mem_filter.1 hz).2; nlinarith⟩
  have hvalue : Real.sqrt (∑ z ∈ P₀, ‖φ z‖ ^ 2) ≤ E₀ :=
    Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
  have hχE : Real.sqrt (∑ z, ‖(χ • φ) z‖ ^ 2) ≤ E₀ := by
    have heq : ∑ z, ‖(χ • φ) z‖ ^ 2 = ∑ z ∈ P, ‖(χ • φ) z‖ ^ 2 := by
      symm
      apply sum_subset (subset_univ P)
      intro z _ hz
      have hzero : χ z = 0 := by
        by_contra hn
        apply hz
        exact mem_filter.2 ⟨mem_univ _, by have := hcut z hn; nlinarith⟩
      simp only [Pi.smul_apply', hzero, zero_smul, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [heq]
    apply Real.sqrt_le_sqrt
    refine sum_le_sum fun z _ ↦ ?_
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hχ z) (norm_nonneg _)).trans_eq (one_mul _)
  have hflat (μ : ι) : Real.sqrt (∑ z ∈ P₀,
      ‖latticeDerivCLM (EuclideanSpace ℂ κ) (Pi.single · 1) 1 μ φ z‖ ^ 2) ≤ E₁ + α * E₀ := by
    have hstep := sqrt_sum_norm_sq_latticeDerivCLM_le_of_covariantDiff
      (Pi.single · 1) U u P₀ μ hα (fun z hz ↦ hU z (mem_filter.1 (hsub hz)).2 μ)
    refine hstep.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hα))
    · apply Real.sqrt_le_sqrt
      exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
        (single_le_sum (f := fun ν : ι ↦ ∑ z ∈ P,
            ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, ν)‖ ^ 2)
          (fun ν (_ : ν ∈ univ) ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ μ))
    · apply Real.sqrt_le_sqrt
      apply sum_le_sum_of_injOn (fun z ↦ z + Pi.single μ 1)
        (fun _ _ _ _ h ↦ add_right_cancel h)
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
        exact mem_filter.2 ⟨mem_univ _, by
          have := (mem_filter.1 hy).2
          have := hplus y μ
          nlinarith⟩
      · intro z _
        exact le_rfl
      · intro z _ _
        exact sq_nonneg _
  have hJlap : (2 * d / (m : ℝ) ^ 2) * Real.sqrt (∑ z ∈ P₀, ‖φ z‖ ^ 2) +
      2 / m * ∑ μ, Real.sqrt (∑ z ∈ P₀,
        ‖latticeDerivCLM (EuclideanSpace ℂ κ) (Pi.single · 1) 1 μ φ z‖ ^ 2) ≤ J₀ := by
    have hsum := sum_le_sum (fun μ (_ : μ ∈ univ) ↦ hflat μ)
    rw [sum_const, card_univ, nsmul_eq_mul] at hsum
    dsimp only [J₀]
    calc
      _ ≤ (2 * d / (m : ℝ) ^ 2) * E₀ + 2 / m * (d * (E₁ + α * E₀)) := by
        gcongr
      _ = _ := by ring
  obtain ⟨hvcut, hcurlcut⟩ := norm_and_norm_coboundary_torusCutoff_smul_le hm 1 h₀ x hH hF
    (fun c hc ↦ hh c (by nlinarith))
    (fun c hc ↦ hdh c (by nlinarith))
  norm_num only [Nat.cast_add, Nat.cast_one, one_add_one_eq_two] at hcurlcut
  have hsourceE : ∑ μ, Real.sqrt (∑ z ∈ P₀,
      ‖h₀ (CubicalCell.linkEquiv (z, μ))‖ ^ 2) ≤ Eₕ := by
    dsimp only [Eₕ, h₀]
    simp only [Equiv.symm_apply_apply]
    exact sum_le_sum fun μ _ ↦ Real.sqrt_le_sqrt
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
  have hann : Real.sqrt (∑ z, ‖(Δ (χ • φ) - χ • Δ φ +
      χ • (fun z ↦ CubicalCochain.codiff (Pi.single · 1) 0 h₀ (CubicalCell.vertexEquiv z)) -
        (fun z ↦ CubicalCochain.codiff (Pi.single · 1) 0 v (CubicalCell.vertexEquiv z))) z‖ ^ 2) ≤
      J₀ + (m : ℝ)⁻¹ * Eₕ := by
    have heq : Δ (χ • φ) - χ • Δ φ +
        χ • (fun z ↦ CubicalCochain.codiff (Pi.single · 1) 0 h₀ (CubicalCell.vertexEquiv z)) -
          (fun z ↦ CubicalCochain.codiff (Pi.single · 1) 0 v (CubicalCell.vertexEquiv z)) =
        (Δ (χ • φ) - χ • Δ φ) +
          (χ • (fun z ↦ CubicalCochain.codiff (Pi.single · 1) 0 h₀ (CubicalCell.vertexEquiv z)) -
            (fun z ↦ CubicalCochain.codiff (Pi.single · 1) 0 v (CubicalCell.vertexEquiv z))) := by
      abel
    rw [heq]
    exact (sqrt_sum_norm_sq_torusCutoff_mixed_commutator_le hm φ h₀ x).trans
      (add_le_add hJlap (mul_le_mul_of_nonneg_left hsourceE (by positivity)))
  have hest := norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_of_local_eq
    hm hmn U Q W u h x hu
  constructor
  · exact hest.1.trans (by gcongr)
  · intro μ
    have hxplus : torusDist x (x + Pi.single μ 1) ≤
        (4 * Fintype.card ι + 4) * (m : ℝ) := by
      have := hplus x μ
      rw [torusDist_self] at this
      nlinarith
    have hrest : ‖((U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1)
        (φ (x + Pi.single μ 1))‖ ≤ α * A :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hU x (by rw [torusDist_self]; positivity) μ)
          (hv (x + Pi.single μ 1) hxplus) (norm_nonneg _) hα)
    exact (hest.2 μ).trans (by gcongr)

/-- The mixed interior estimate with the cut source, residual and annular energy bounded.
Only the source value and its cochain curl are bounded locally;
`norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_of_holonomyCurl`
derives this curl bound for the coordinate image of the gauge-transformed holonomy source.
The periodic closure is `exists_mixed_adjointColour_bounds_explicit_of_plaquette`. -/
theorem norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_of_local
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (W : (ι → ZMod n) → ℝ) (u : (ι → ZMod n) × κ → ℂ)
    (h : ((ι → ZMod n) × ι) × κ → ℂ)
    (hu : multiscaleOperatorW U Q W *ᵥ u = (torusDiffMatrix U)ᴴ *ᵥ h)
    (x : ι → ZMod n) {α β A B H F V : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hU : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖(U ⟨z, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ α)
    (hdiv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖divergence (Pi.single · 1) (fun l ↦
        (U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) z‖ ≤ β)
    (hv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField u z‖ ≤ A)
    (hDv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ≤ B)
    (hh : ∀ c : CubicalCell (ι → ZMod n) ι 1,
      torusDist x c.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField h (CubicalCell.linkEquiv.symm c)‖ ≤ H)
    (hdh : ∀ c : CubicalCell (ι → ZMod n) ι 2,
      torusDist x c.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖CubicalCochain.coboundary (Pi.single · 1) 1
        (fun c ↦ euclideanField h (CubicalCell.linkEquiv.symm c)) c‖ ≤ F)
    (hmass : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) z‖ ≤ V) :
    let d := Fintype.card ι
    let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ))
    let E₀ := Real.sqrt (∑ z ∈ P, ‖euclideanField u z‖ ^ 2)
    let E₁ := Real.sqrt (∑ μ, ∑ z ∈ P,
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ^ 2)
    let Eₕ := ∑ μ, Real.sqrt (∑ z ∈ P, ‖euclideanField h (z, μ)‖ ^ 2)
    let S := d * α * H + V + β * A + 2 * d * α * B + 3 * d * α ^ 2 * A
    let J := (2 * d / (m : ℝ) ^ 2) * E₀ + 2 * d / m * (E₁ + α * E₀) + (m : ℝ)⁻¹ * Eₕ
    ‖euclideanField u x‖ ≤ Real.sqrt (5 ^ d / (m : ℝ) ^ d) * E₀ + 4 * d * m * H +
      (m : ℝ) ^ 2 * S + Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) * J ∧
    ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
      Real.sqrt (15 * 20 ^ d / (m : ℝ) ^ (d + 2)) * E₀ +
      (2 * H + 4 * (d - 1 : ℕ) * m * (F + 2 * (m : ℝ)⁻¹ * H)) + 2 * m * S +
      Real.sqrt (444 * (d + 2).factorial * 320 ^ d * (m : ℝ) ^ 4 /
        (m : ℝ) ^ (d + 2)) * J + α * A := by
  exact norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_of_local_of_local_eq
    hm hmn U Q W u h x
    (fun z _ ↦ congrArg (fun v ↦ euclideanField v z) hu)
    hα hβ hA hB hH hF hV hU hdiv hv hDv hh hdh hmass

/-- The mixed holonomy-curl estimate needs the equation only on the cutoff support.
This is a reduction step for rs17 O-7; its Dirichlet endpoints remain owed. -/
theorem
    norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_of_holonomyCurl_of_local_eq
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (W : (ι → ZMod n) → ℝ) (u : (ι → ZMod n) × κ → ℂ)
    {𝒜 : Type*} [CStarAlgebra 𝒜]
    (f : 𝒜 →L[ℝ] EuclideanSpace ℂ κ)
    (V₀ : LatticeLink (ι → ZMod n) ι → unitary 𝒜)
    (g : (ι → ZMod n) → unitary 𝒜) (Z : LatticeLink (ι → ZMod n) ι → 𝒜)
    (x : ι → ZMod n)
    (hu : ∀ z, torusCutoff m (3 * m) x z ≠ 0 →
      euclideanField (multiscaleOperatorW U Q W *ᵥ u) z =
        euclideanField ((torusDiffMatrix U)ᴴ *ᵥ (fun b ↦ f (frameConjC g Z ⟨b.1.1, b.1.2⟩) b.2)) z)
    {α β δ A B H F V : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hU : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖(U ⟨z, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ α)
    (hdiv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖divergence (Pi.single · 1) (fun l ↦
        (U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) z‖ ≤ β)
    (hv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField u z‖ ≤ A)
    (hDv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ≤ B)
    (hV₀ : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) + 1 →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V₀ l :
        unitary 𝒜) : 𝒜) - 1‖ ≤ δ)
    (hZ : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) + 1 → ‖Z l‖ ≤ H)
    (hcZ : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      torusDist x p.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖covariantCurlC (Pi.single · 1) V₀ Z p‖ ≤ F)
    (hmass : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) z‖ ≤ V) :
    let h := fun b : ((ι → ZMod n) × ι) × κ ↦
      f (frameConjC g Z ⟨b.1.1, b.1.2⟩) b.2
    let H₁ := ‖f‖ * H
    let F₁ := ‖f‖ * (F + 32 * δ * H)
    let d := Fintype.card ι
    let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ))
    let E₀ := Real.sqrt (∑ z ∈ P, ‖euclideanField u z‖ ^ 2)
    let E₁ := Real.sqrt (∑ μ, ∑ z ∈ P,
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ^ 2)
    let Eₕ := ∑ μ, Real.sqrt (∑ z ∈ P, ‖euclideanField h (z, μ)‖ ^ 2)
    let S := d * α * H₁ + V + β * A + 2 * d * α * B + 3 * d * α ^ 2 * A
    let J := (2 * d / (m : ℝ) ^ 2) * E₀ + 2 * d / m * (E₁ + α * E₀) + (m : ℝ)⁻¹ * Eₕ
    ‖euclideanField u x‖ ≤ Real.sqrt (5 ^ d / (m : ℝ) ^ d) * E₀ + 4 * d * m * H₁ +
      (m : ℝ) ^ 2 * S + Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) * J ∧
    ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
      Real.sqrt (15 * 20 ^ d / (m : ℝ) ^ (d + 2)) * E₀ +
      (2 * H₁ + 4 * (d - 1 : ℕ) * m * (F₁ + 2 * (m : ℝ)⁻¹ * H₁)) + 2 * m * S +
      Real.sqrt (444 * (d + 2).factorial * 320 ^ d * (m : ℝ) ^ 4 /
        (m : ℝ) ^ (d + 2)) * J + α * A := by
  let h := fun b : ((ι → ZMod n) × ι) × κ ↦
    f (frameConjC g Z ⟨b.1.1, b.1.2⟩) b.2
  have hh (c : CubicalCell (ι → ZMod n) ι 1)
      (hc : torusDist x c.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ)) :
      ‖euclideanField h (CubicalCell.linkEquiv.symm c)‖ ≤ ‖f‖ * H := by
    obtain ⟨⟨z, μ⟩, rfl⟩ := CubicalCell.linkEquiv.surjective c
    rw [Equiv.symm_apply_apply]
    change ‖f (frameConjC g Z ⟨z, μ⟩)‖ ≤ _
    refine (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [frameConjC_apply, norm_unitaryConj_apply]
    exact hZ ⟨z, μ⟩ (by simpa only [CubicalCell.linkEquiv_apply] using hc.trans (by linarith))
  have hdh (c : CubicalCell (ι → ZMod n) ι 2)
      (hc : torusDist x c.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ)) :
      ‖CubicalCochain.coboundary (Pi.single · 1) 1
        (fun c ↦ euclideanField h (CubicalCell.linkEquiv.symm c)) c‖ ≤
        ‖f‖ * (F + 32 * δ * H) := by
    obtain ⟨p, rfl⟩ := LatticePlaquette.equivCubicalCell.surjective c
    have hp : torusDist x p.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) := hc
    have hbase : torusDist x p.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) + 1 :=
      hp.trans (le_add_of_nonneg_right zero_le_one)
    have hplus (μ : ι) : torusDist x (p.site + Pi.single μ 1) ≤
        (4 * Fintype.card ι + 4) * (m : ℝ) + 1 :=
      (torusDist_triangle x p.site _).trans
        ((add_le_add hp (torusDist_add_single_le p.site μ)))
    have heq (c : CubicalCell (ι → ZMod n) ι 1) :
        euclideanField h (CubicalCell.linkEquiv.symm c) =
          f (frameConjC g Z (LatticeLink.equivCubicalCell.symm c)) := by
      obtain ⟨⟨z, μ⟩, rfl⟩ := CubicalCell.linkEquiv.surjective c
      rw [LatticeLink.equivCubicalCell_symm_linkEquiv, Equiv.symm_apply_apply]
      ext i
      rfl
    simp_rw [heq]
    have hboundary : ∀ l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p),
        ‖Z l‖ ≤ H := by
      intro l hl
      simp only [plaquetteWord, pathLinks_cons, pathLinks_nil, stepLink, stepTarget,
        ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact hZ _ (by dsimp; linarith)
      · exact hZ _ (hplus p.dir1)
      · apply hZ
        convert hplus p.dir2 using 1
        congr 1
        abel_nf
      · apply hZ
        convert hbase using 1
        congr 1
        abel_nf
    exact norm_coboundary_map_frameConjC_le_of_links (Pi.single · 1) V₀ f g Z p
      hboundary (hcZ p hp) (hV₀ _ (by dsimp; linarith))
      (hV₀ _ (hplus p.dir1)) (hV₀ _ (hplus p.dir2)) (hV₀ _ (by dsimp; linarith))
  exact norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_of_local_of_local_eq
    hm hmn U Q W u h x hu hα hβ hA hB (by positivity) (by positivity) hV
    hU hdiv hv hDv hh hdh hmass

/-- The mixed local heat estimate for the coordinate image of a gauge-transformed algebra
field. The flat source curl is derived from its original holonomy curl; individual source
first differences and source divergence are absent. The periodic closure is
`exists_mixed_adjointColour_bounds_explicit_of_plaquette`. -/
theorem norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_of_holonomyCurl
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (W : (ι → ZMod n) → ℝ) (u : (ι → ZMod n) × κ → ℂ)
    {𝒜 : Type*} [CStarAlgebra 𝒜]
    (f : 𝒜 →L[ℝ] EuclideanSpace ℂ κ)
    (V₀ : LatticeLink (ι → ZMod n) ι → unitary 𝒜)
    (g : (ι → ZMod n) → unitary 𝒜) (Z : LatticeLink (ι → ZMod n) ι → 𝒜)
    (hu : multiscaleOperatorW U Q W *ᵥ u = (torusDiffMatrix U)ᴴ *ᵥ
      (fun b ↦ f (frameConjC g Z ⟨b.1.1, b.1.2⟩) b.2))
    (x : ι → ZMod n) {α β δ A B H F V : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hU : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖(U ⟨z, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ α)
    (hdiv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖divergence (Pi.single · 1) (fun l ↦
        (U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) z‖ ≤ β)
    (hv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField u z‖ ≤ A)
    (hDv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ≤ B)
    (hV₀ : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) + 1 →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V₀ l :
        unitary 𝒜) : 𝒜) - 1‖ ≤ δ)
    (hZ : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) + 1 → ‖Z l‖ ≤ H)
    (hcZ : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      torusDist x p.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖covariantCurlC (Pi.single · 1) V₀ Z p‖ ≤ F)
    (hmass : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) z‖ ≤ V) :
    let h := fun b : ((ι → ZMod n) × ι) × κ ↦
      f (frameConjC g Z ⟨b.1.1, b.1.2⟩) b.2
    let H₁ := ‖f‖ * H
    let F₁ := ‖f‖ * (F + 32 * δ * H)
    let d := Fintype.card ι
    let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ))
    let E₀ := Real.sqrt (∑ z ∈ P, ‖euclideanField u z‖ ^ 2)
    let E₁ := Real.sqrt (∑ μ, ∑ z ∈ P,
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ^ 2)
    let Eₕ := ∑ μ, Real.sqrt (∑ z ∈ P, ‖euclideanField h (z, μ)‖ ^ 2)
    let S := d * α * H₁ + V + β * A + 2 * d * α * B + 3 * d * α ^ 2 * A
    let J := (2 * d / (m : ℝ) ^ 2) * E₀ + 2 * d / m * (E₁ + α * E₀) + (m : ℝ)⁻¹ * Eₕ
    ‖euclideanField u x‖ ≤ Real.sqrt (5 ^ d / (m : ℝ) ^ d) * E₀ + 4 * d * m * H₁ +
      (m : ℝ) ^ 2 * S + Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) * J ∧
    ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
      Real.sqrt (15 * 20 ^ d / (m : ℝ) ^ (d + 2)) * E₀ +
      (2 * H₁ + 4 * (d - 1 : ℕ) * m * (F₁ + 2 * (m : ℝ)⁻¹ * H₁)) + 2 * m * S +
      Real.sqrt (444 * (d + 2).factorial * 320 ^ d * (m : ℝ) ^ 4 /
        (m : ℝ) ^ (d + 2)) * J + α * A := by
  exact norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_of_holonomyCurl_of_local_eq
    hm hmn U Q W u f V₀ g Z x
    (fun z _ ↦ congrArg (fun v ↦ euclideanField v z) hu)
    hα hβ hδ hA hB hH hF hV hU hdiv hv hDv hV₀ hZ hcZ hmass

end LatticeGauge.Multiscale
