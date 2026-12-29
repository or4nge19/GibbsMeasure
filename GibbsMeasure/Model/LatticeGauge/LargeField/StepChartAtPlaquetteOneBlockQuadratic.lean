/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteOneBlockLocal
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondOfLipSumSq

/-!
# The nonlinear part of a row of the new averages in the sum of squares over its two blocks

T. Bałaban, CMP 98 (1985) 17, Proposition 4 bounds the nonlinear part `C_j` of the averages in the
supremum norm. At the carrier's tower of one-step averages (`towerNewCoordC`) the first-derivative
bound of `exists_norm_fderiv_towerNewCoordC_apply_le_blockPairSum_of_fine_plaquette_of_doubleBlock`
(supremum of the field on the two blocks of the coarse link in the base point, sum in the direction)
gives the `l²` form: `‖Q_c(Z) - Q_c(0) - Q_c′(0) Z‖ ≤ C s^{2-d} ∑_b ‖Z b‖²`, the sum over the fine
links of the two blocks of `c`, on the half radius.

* `exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq`.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The nonlinear part of a row of the continued chart in the sum of squares over the two blocks
of the coarse link** (the `l²` form of CMP 98 Proposition 4), at the hypotheses and the constants of
`exists_norm_fderiv_towerNewCoordC_apply_le_blockPairSum_of_fine_plaquette_of_doubleBlock`, on the
half radius `‖Z_c‖ < e / 2`. The bound needs the tower of one-step averages: for an average over
single contours through a block centre the sum-of-squares form fails (the multiplicity of the
central axis grows like `s^d`; a scaling computation, not formalised here). -/
theorem exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        a * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (j : ℕ) (e : ℝ), 0 < e → e ≤ ρ₁ →
      8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) *
        Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * ((L : ℝ) ^ (K - (j + 1)) *
        Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ r / 4 →
      16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
          ((L : ℝ) ^ (K - (j + 1)) *
            Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) * e) ≤ 1 →
      ∀ m, j ≤ m → m ≤ K → ∀ (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
        (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      ‖(fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        if towerIndex L N K m l.site ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m))) ∧
            towerIndex L N K m (l.site + Pi.single l.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m)))
        then Z l else 0)‖ < e / 2 →
      ‖towerNewCoordC contourFamily U m Z c - towerNewCoordC contourFamily U m 0 c -
          fderiv ℂ (fun x ↦ towerNewCoordC contourFamily U m x c) 0 Z‖ ≤
        3 * (16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
          ((L : ℝ) ^ (K - m) *
            Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) *
          ((((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) *
            Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))))) *
          blockPairSum (towerIndex L N K m) (fun b ↦ ‖Z b‖ ^ 2) c := by
  obtain ⟨r, hr, B, hB, C₁', hC₁', a₀, ha₀, ρ₁, hρ₁, H⟩ :=
    exists_norm_fderiv_towerNewCoordC_apply_le_blockPairSum_of_fine_plaquette_of_doubleBlock
      (ι := ι) A hL
  refine ⟨r, hr, B, hB, C₁', hC₁', a₀, ha₀, ρ₁, hρ₁,
    fun M₀ hM₀ hM₀4 N K _ hN hN' U a ha haa₀ hU j e he0 he h1 h2 h3 m hjm hmK c Z hZ ↦ ?_⟩
  have Hc := fun Z' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
    H M₀ hM₀ hM₀4 N K hN hN' U a ha haa₀ hU j e he0 he h1 h2 h3 m hjm hmK c Z'
  obtain ⟨s, hs⟩ : ∃ s : Finset (LatticeLink (ι → ZMod (towerSize L N K)) ι),
      s = Finset.univ.filter (fun b : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        towerIndex L N K m b.site ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m))) ∧
          towerIndex L N K m (b.site + Pi.single b.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m)))) :=
    ⟨_, rfl⟩
  have hres : ∀ x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (fun b ↦ if b ∈ s then x b else 0) =
        fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K m l.site ∈
                ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m))) ∧
              towerIndex L N K m (l.site + Pi.single l.dir 1) ∈
                ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m)))
          then x l else 0 := fun x ↦ funext fun b ↦ by
    by_cases hc : towerIndex L N K m b.site ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m))) ∧
        towerIndex L N K m (b.site + Pi.single b.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m)))
    · have hb : b ∈ s := by
        rw [hs]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ b, hc⟩
      simp only [hb, hc, and_self, ↓reduceIte]
    · have hb : b ∉ s := by
        rw [hs]
        exact fun h ↦ hc (Finset.mem_filter.1 h).2
      simp only [hb, hc, ↓reduceIte]
  have hbps : ∀ f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ,
      blockPairSum (towerIndex L N K m) f c = ∑ b ∈ s, f b := fun f ↦ by
    rw [hs, blockPairSum_apply]
  obtain ⟨Mc, hMc⟩ : ∃ Mc : ℝ,
      Mc = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
          ((L : ℝ) ^ (K - m) *
            Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) *
          ((((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) *
            Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))))) := ⟨_, rfl⟩
  have hB' : 0 ≤ B := hB
  have hMc0 : 0 ≤ Mc := by
    rw [hMc]
    positivity
  have key := norm_sub_sub_fderiv_zero_apply_le_sum_sq_of_forall_norm_fderiv_sub_le
    (g := fun x ↦ towerNewCoordC contourFamily U m x c) s (e := e) hMc0
    (fun x hx ↦ (Hc x (by rwa [hres x] at hx)).1)
    (fun x δ hx ↦ by
      have h := ((Hc x (by rwa [hres x] at hx)).2 δ).2
      rw [hbps] at h
      rw [hres x, hMc]
      exact h.trans (le_of_eq (by ring)))
    (z := Z) (by rwa [hres Z])
  rw [hbps]
  rw [hMc] at key
  exact key

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq
