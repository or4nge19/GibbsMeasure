/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordSecondJet
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondOfLipSumSq

/-!
# The nonlinear part of a row of the new averages under a local plaquette bound

T. Bałaban, CMP 98 (1985), 17, Proposition 4 in the `l²` form, at the carrier's new average: under
a plaquette bound `a s⁻²`, `s = L^{K-i}`, on the rectangle of the two blocks of a coarse link `c`
of level `i` ONLY, the row `Z ↦ Q_c(Z)` of the continued chart obeys
`‖Q_c(Z) - Q_c(0) - Q_c′(0) Z‖ ≤ C s^{2-d} ∑_b ‖Z b‖²` (the sum over the fine links of the two
blocks) whenever the field on the two blocks is below `ρ₂ / s`, with `a₀`, `C`, `ρ₂` depending on
`d`, `L` and the algebra only.

* `exists_pos_forall_pow_mul_mul_inv_pow_le`: radii `ρ L^{-k}` meeting the smallness conditions
  of the one-block bounds uniformly in `k`.
* `exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_rect_plaquette`.
-/

@[expose] public section

open Complex Filter Topology

namespace LatticeGauge

/-- **Radii `ρ L^{-k}` of the one-block bounds**: for `1 ≤ L` and nonnegative `Y₁, Y₂, Y₃`, `Γ₀`
there is `ρ > 0` with `ρ L^{-k} ≤ ρ₁`, `Y₁ (L^k Γ) (ρ L^{-k}) ≤ c₁` and
`Yᵢ (L^{k-1} Γ) (ρ L^{-k}) ≤ cᵢ` (`i = 2, 3`) for every `k` and every `0 ≤ Γ ≤ Γ₀`. -/
theorem exists_pos_forall_pow_mul_mul_inv_pow_le {Lr Y₁ Y₂ Y₃ c₁ c₂ c₃ ρ₁ Γ₀ : ℝ} (hL : 1 ≤ Lr)
    (hY₁ : 0 ≤ Y₁) (hY₂ : 0 ≤ Y₂) (hY₃ : 0 ≤ Y₃) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hρ₁ : 0 < ρ₁) (hΓ₀ : 0 ≤ Γ₀) :
    ∃ ρ > 0, ∀ (k : ℕ) (Γ : ℝ), 0 ≤ Γ → Γ ≤ Γ₀ →
      ρ * (Lr ^ k)⁻¹ ≤ ρ₁ ∧ Y₁ * (Lr ^ k * Γ) * (ρ * (Lr ^ k)⁻¹) ≤ c₁ ∧
      Y₂ * (Lr ^ (k - 1) * Γ) * (ρ * (Lr ^ k)⁻¹) ≤ c₂ ∧
      Y₃ * (Lr ^ (k - 1) * Γ) * (ρ * (Lr ^ k)⁻¹) ≤ c₃ := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min ρ₁ (min (c₁ / (Y₁ * Γ₀ + 1))
      (min (c₂ / (Y₂ * Γ₀ + 1)) (c₃ / (Y₃ * Γ₀ + 1)))) := ⟨_, rfl⟩
  have hY₁Γ : 0 ≤ Y₁ * Γ₀ := mul_nonneg hY₁ hΓ₀
  have hY₂Γ : 0 ≤ Y₂ * Γ₀ := mul_nonneg hY₂ hΓ₀
  have hY₃Γ : 0 ≤ Y₃ * Γ₀ := mul_nonneg hY₃ hΓ₀
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact lt_min hρ₁ (lt_min (div_pos hc₁ (by linarith))
      (lt_min (div_pos hc₂ (by linarith)) (div_pos hc₃ (by linarith))))
  have hρ1 : ρ ≤ ρ₁ := by rw [hρ]; exact min_le_left _ _
  have hb : ∀ Y c : ℝ, 0 ≤ Y * Γ₀ → ρ ≤ c / (Y * Γ₀ + 1) → Y * Γ₀ * ρ ≤ c := by
    intro Y c hY h
    have h1 : ρ * (Y * Γ₀ + 1) ≤ c := (le_div_iff₀ (by linarith)).1 h
    nlinarith
  have h1 := hb Y₁ c₁ hY₁Γ (by rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _))
  have h2 := hb Y₂ c₂ hY₂Γ
    (by rw [hρ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 := hb Y₃ c₃ hY₃Γ
    (by rw [hρ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨ρ, hρ0, fun k Γ hΓ hΓΓ₀ ↦ ?_⟩
  have hpk : 0 < Lr ^ k := pow_pos (by linarith) k
  have hq : ∀ m, m ≤ k → Lr ^ m * (Lr ^ k)⁻¹ ≤ 1 := fun m hm ↦ by
    rw [mul_inv_le_iff₀ hpk, one_mul]
    exact pow_le_pow_right₀ hL hm
  have hsc : ∀ Y : ℝ, ∀ m, 0 ≤ Y → m ≤ k →
      Y * (Lr ^ m * Γ) * (ρ * (Lr ^ k)⁻¹) ≤ Y * Γ₀ * ρ := by
    intro Y m hY hm
    have hq0 : 0 ≤ Lr ^ m * (Lr ^ k)⁻¹ := by positivity
    calc Y * (Lr ^ m * Γ) * (ρ * (Lr ^ k)⁻¹) = Y * Γ * ρ * (Lr ^ m * (Lr ^ k)⁻¹) := by ring
      _ ≤ Y * Γ * ρ * 1 :=
          mul_le_mul_of_nonneg_left (hq m hm) (mul_nonneg (mul_nonneg hY hΓ) hρ0.le)
      _ ≤ Y * Γ₀ * ρ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓΓ₀ hY) hρ0.le
  refine ⟨?_, (hsc Y₁ k hY₁ le_rfl).trans h1, (hsc Y₂ (k - 1) hY₂ (Nat.sub_le k 1)).trans h2,
    (hsc Y₃ (k - 1) hY₃ (Nat.sub_le k 1)).trans h3⟩
  have h0 := hq 0 (Nat.zero_le k)
  rw [pow_zero, one_mul] at h0
  calc ρ * (Lr ^ k)⁻¹ ≤ ρ * 1 := mul_le_mul_of_nonneg_left h0 hρ0.le
    _ = ρ := mul_one ρ
    _ ≤ ρ₁ := hρ1

open LargeField

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The nonlinear part of a row of the new averages under a plaquette bound on its two blocks
only** (the `l²` form of CMP 98 Proposition 4). For `2 ≤ L` there are `a₀ > 0`, `C ≥ 0`, `ρ₂ > 0`
and `ν₁`, depending on `d`, `L` and the algebra, such that for every torus base `N ≥ ν₁`, depth `K`,
level `i ≤ K` and coarse link `c` of level `i` (`s = L^{K-i}`): if the plaquettes of `U` in the
rectangle of the two blocks of `c` are within `a s⁻²` of `1`, `0 ≤ a ≤ a₀`, then every field `Z`
whose restriction `Z_c` to the fine links of the two blocks has `‖Z_c‖ < ρ₂ / s` satisfies
`‖Q_c(Z) - Q_c(0) - Q_c′(0) Z‖ ≤ C s^{2-d} ∑_b ‖Z b‖²`, the sum over the same links. Proof: the fold
and the rebasing of `exists_norm_fderiv_fderiv_towerNewCoordC_apply_le_of_rect_plaquette` write the
row as `g ∘ T`, `g` a row of level `0` of a tower whose plaquettes are all within `a s⁻²` of `1`;
the first-derivative bound of
`exists_norm_fderiv_towerNewCoordC_apply_le_blockPairSum_of_fine_plaquette_of_doubleBlock` at the
radius `ρ L^{-k}` (`exists_pos_forall_pow_mul_mul_inv_pow_le`) and
`norm_comp_sub_sub_fderiv_zero_apply_le_sum_sq_of_forall_norm_fderiv_sub_le`. -/
theorem exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_rect_plaquette
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ a₀ > 0, ∃ C ≥ 0, ∃ ρ₂ > 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      ∀ (i : ℕ), i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      (∀ (j : ι → ℕ) (μ ν : ι) (h : μ < ν),
        (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
            unitary A) : A) - 1‖ ≤ a * (((L : ℝ) ^ (K - i))⁻¹) ^ 2) →
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
            towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Z l else 0‖ <
        ρ₂ * ((L : ℝ) ^ (K - i))⁻¹ →
      ‖towerNewCoordC contourFamily U i Z c - towerNewCoordC contourFamily U i 0 c -
          fderiv ℂ (fun x ↦ towerNewCoordC contourFamily U i x c) 0 Z‖ ≤
        C * ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * ((L : ℝ) ^ (K - i)) ^ 2) *
          blockPairSum (towerIndex L N K i) (fun b ↦ ‖Z b‖ ^ 2) c := by
  obtain ⟨r, hr, B, hB, C₁', hC₁', a₀, ha₀, ρ₁, hρ₁, H⟩ :=
    exists_norm_fderiv_towerNewCoordC_apply_le_blockPairSum_of_fine_plaquette_of_doubleBlock
      (ι := ι) A hL
  have hL0 : 0 < L := NeZero.pos L
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = 4 + 2 * (coarsePlaquetteRadius ι L + 1) := ⟨_, rfl⟩
  have hM₀1 : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ := by rw [hM₀]; nlinarith
  have hM₀4 : 4 ≤ M₀ := by omega
  obtain ⟨Γ₀, hΓ₀⟩ : ∃ Γ₀ : ℝ,
      Γ₀ = Real.exp (4 * Fintype.card ι * C₁' * a₀ / (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) *
      (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hB8 : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (sq_nonneg r)
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hB8) (by positivity)) (by positivity)
  have hΓ₀0 : 0 ≤ Γ₀ := by rw [hΓ₀]; positivity
  obtain ⟨ρ, hρ0, hρ⟩ := exists_pos_forall_pow_mul_mul_inv_pow_le (Lr := (L : ℝ)) (by linarith)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hB8) (by norm_num : (0 : ℝ) ≤ 2) hC₃0
    (by positivity : (0 : ℝ) < (L : ℝ) ^ 2) (by linarith : (0 : ℝ) < r / 4) zero_lt_one hρ₁ hΓ₀0
  refine ⟨a₀, ha₀, 3 * (C₃ * Γ₀ ^ 2), mul_nonneg (by norm_num) (mul_nonneg hC₃0 (sq_nonneg _)),
    ρ / 2, half_pos hρ0, M₀ + 2 * ((2 * Fintype.card ι + 3) * L + 1),
    fun N K _ hN U a ha haa₀ i hi c hloc Z hZ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [Nat.add_sub_cancel_left] at hloc hZ ⊢
  obtain ⟨c', hc'⟩ : ∃ c' : LatticeLink (ι → ZMod (towerSize L (towerSize L N i) 0)) ι, c' = c :=
    ⟨c, rfl⟩
  have hNM : N ≤ towerSize L N i := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos hL0 i)
  have hM4 : 4 ≤ towerSize L N i := by omega
  have hn : towerSize L N (i + k) = L ^ k * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, pow_add]
    ring
  -- the fold of `U` onto the rectangle of the two blocks of `c`
  have hq : ∀ ν, 2 * (fun κ ↦ if κ = c.dir then 2 * L ^ k - 1 else L ^ k - 1) ν <
      towerSize L N (i + k) := by
    intro ν
    have hs : 0 < L ^ k := pow_pos hL0 k
    have h4 : 4 * L ^ k ≤ towerSize L N (i + k) :=
      hn ▸ (by rw [mul_comm 4]; exact Nat.mul_le_mul_left _ hM4)
    dsimp only
    split_ifs <;> omega
  obtain ⟨V, hV, hVU⟩ := exists_periodicExtension_norm_plaquette_le
    (a := towerCorner L N (i + k) i c.site)
    (q := fun κ ↦ if κ = c.dir then 2 * L ^ k - 1 else L ^ k - 1) hq
    (δ := a * (((L : ℝ) ^ k)⁻¹) ^ 2) (mul_nonneg ha (sq_nonneg _)) U hloc
  -- the row of `U` is the row of `V`
  have hrow : ∀ Z, towerNewCoordC contourFamily U i Z c =
      towerNewCoordC contourFamily V i Z c := by
    intro Z
    refine towerNewCoordC_apply_congr_of_towerIndex contourFamily isContourChoice_contourFamily
      (Nat.le_add_right i k) c fun l h1 h2 ↦ ⟨?_, rfl⟩
    have hj : ∀ κ, (l.site κ - towerCorner L N (i + k) i c.site κ).val ≤
        if κ = c.dir then 2 * L ^ k - 1 else L ^ k - 1 := fun κ ↦ by
      have := val_sub_towerCorner_le_of_towerIndex (Nat.le_add_right i k) (by omega) c h1 κ
      simpa only [Nat.add_sub_cancel_left] using this
    have hjl : (l.site l.dir - towerCorner L N (i + k) i c.site l.dir).val <
        if l.dir = c.dir then 2 * L ^ k - 1 else L ^ k - 1 := by
      have := val_sub_towerCorner_lt_of_towerIndex (Nat.le_add_right i k) (by omega) c l h1 h2
      simpa only [Nat.add_sub_cancel_left] using this
    have hl : l = ⟨towerCorner L N (i + k) i c.site + fun κ ↦
        (((l.site κ - towerCorner L N (i + k) i c.site κ).val : ℕ) :
          ZMod (towerSize L N (i + k))), l.dir⟩ := by
      refine LatticeLink.ext ?_ rfl
      funext κ
      simp
    rw [hl]
    exact (hVU _ l.dir hj hjl).symm
  -- the row of `V` at the level `i` is the row of level `0` of the tower over `towerSize L N i`
  have hreb : ∀ Z, towerNewCoordC contourFamily V i Z c =
      towerNewCoordC contourFamily
        (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
        (fun l' ↦ Z (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) c' :=
    fun Z ↦ ((towerNewCoordC_towerSize_castLink contourFamily V Z 0 c').trans
      (congrArg (towerNewCoordC contourFamily V (i + 0) Z) ((castLink_self _ c').trans hc'))).symm
  have hV' : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) p :
        unitary A) : A) - 1‖ ≤ a * (((L : ℝ) ^ k)⁻¹) ^ 2 := fun p ↦ by
    rw [plaquetteHolonomy_castLink (towerSize_add L N i k) V p]
    exact hV _
  obtain ⟨Γa, hΓa⟩ : ∃ Γa : ℝ,
      Γa = Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  have hΓa0 : 0 ≤ Γa := by rw [hΓa]; positivity
  have hL21 : 0 < (L : ℝ) * ((L : ℝ) ^ 2 - 1) := by nlinarith
  have hΓaΓ₀ : Γa ≤ Γ₀ := by
    rw [hΓa, hΓ₀, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left haa₀ (mul_nonneg (by positivity) hC₁')) hL21.le
  -- the radius `e = ρ L^{-k}`
  obtain ⟨heρ, he1, he2, he3⟩ := hρ k Γa hΓa0 hΓaΓ₀
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ρ * ((L : ℝ) ^ k)⁻¹ := ⟨_, rfl⟩
  rw [← he] at heρ he1 he2 he3
  have he0 : 0 < e := by rw [he]; exact mul_pos hρ0 (inv_pos.2 (pow_pos (Nat.cast_pos.2 hL0) k))
  have hLM : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N i := by
    have : towerSize L N i ≤ L * towerSize L N i := Nat.le_mul_of_pos_left _ hL0
    omega
  have G := fun (Z' : LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A) ↦
    H M₀ hM₀1 hM₀4 (towerSize L N i) k (by omega) hLM
      (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) a ha
      haa₀ hV' 0 e he0 heρ (by rw [Nat.sub_zero, ← hΓa]; exact he1)
      (by rw [zero_add, ← hΓa]; exact he2)
      (by rw [zero_add, ← hΓa, ← hC₃]; linarith [he3]) 0 le_rfl (Nat.zero_le k) c' Z'
  -- the restrictions to the two blocks
  let P : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A) :=
    ContinuousLinearMap.pi fun l ↦
      if towerIndex L N (i + k) i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N (i + k) i (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _)
      then ContinuousLinearMap.proj l else 0
  have hP : ∀ x l, P x l =
      if towerIndex L N (i + k) i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N (i + k) i (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) then x l else 0 := by
    intro x l
    simp only [P, ContinuousLinearMap.pi_apply]
    split_ifs <;> simp
  let P' : (LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A) :=
    ContinuousLinearMap.pi fun l ↦
      if towerIndex L (towerSize L N i) k 0 l.site ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
          towerIndex L (towerSize L N i) k 0 (l.site + Pi.single l.dir 1) ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)
      then ContinuousLinearMap.proj l else 0
  have hP' : ∀ x l, P' x l =
      if towerIndex L (towerSize L N i) k 0 l.site ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
          towerIndex L (towerSize L N i) k 0 (l.site + Pi.single l.dir 1) ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) then x l else 0 := by
    intro x l
    simp only [P', ContinuousLinearMap.pi_apply]
    split_ifs <;> simp
  let T : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A) :=
    ContinuousLinearMap.pi fun l' ↦
      ContinuousLinearMap.proj
        (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')
  have hT : ∀ x l', T x l' =
      x (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l') := fun _ _ ↦ rfl
  have hcond : ∀ l' : LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι,
      (towerIndex L (towerSize L N i) k 0 l'.site ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
          towerIndex L (towerSize L N i) k 0 (l'.site + Pi.single l'.dir 1) ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)) ↔
        (towerIndex L N (i + k) i
            (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l').site ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N (i + k) i
            ((castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l').site +
              Pi.single
                (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l').dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _)) := by
    intro l'
    simp only [castLink]
    rw [towerIndex_castSite_towerSize_add_of_castSite,
      ← castSite_add_single_of_eq (towerSize_add L N i k).symm,
      towerIndex_castSite_towerSize_add_of_castSite, hc']
    exact Iff.rfl
  have hPT : ∀ z, ‖P' (T z)‖ ≤ ‖P z‖ := by
    intro z
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l' ↦ ?_
    rw [hP', hT]
    split_ifs with h
    · have h' := (hcond l').1 h
      have e1 : P z (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l') =
          z (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l') := by
        rw [hP, ite_eq_left h']
      rw [← e1]
      exact norm_le_pi_norm _ _
    · rw [norm_zero]
      exact norm_nonneg _
  have hPZ : ∀ z', P' z' = fun l ↦
      if towerIndex L (towerSize L N i) k 0 l.site ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
          towerIndex L (towerSize L N i) k 0 (l.site + Pi.single l.dir 1) ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) then z' l else 0 :=
    fun z' ↦ funext fun l ↦ hP' z' l
  have hd : ∀ z', ‖P' z'‖ < e → DifferentiableAt ℂ
      (fun x ↦ towerNewCoordC contourFamily
        (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
        x c') z' := fun z' hz' ↦ (G z' (lt_of_eq_of_lt (congrArg norm (hPZ z')).symm hz')).1
  have hbps : ∀ δ : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A,
      blockPairSum (towerIndex L (towerSize L N i) k 0) (fun b ↦ ‖T δ b‖) c' =
        blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c := fun δ ↦
    (congrArg (blockPairSum (towerIndex L (towerSize L N i) k 0) (fun b ↦ ‖T δ b‖)) hc').trans
      (blockPairSum_castLink_towerSize_add (fun b ↦ ‖δ b‖) c)
  have hfun : (fun Z ↦ towerNewCoordC contourFamily U i Z c) =
      (fun x ↦ towerNewCoordC contourFamily
        (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
        x c') ∘ T := funext fun Z ↦ (hrow Z).trans (hreb Z)
  -- the restriction set of the two blocks of `c`
  obtain ⟨s, hs⟩ : ∃ s : Finset (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι),
      s = Finset.univ.filter (fun b : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι ↦
        towerIndex L N (i + k) i b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N (i + k) i (b.site + Pi.single b.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _)) := ⟨_, rfl⟩
  have hres : ∀ x : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A,
      (fun b ↦ if b ∈ s then x b else 0) = P x := fun x ↦ funext fun b ↦ by
    rw [hP x b]
    by_cases hc : towerIndex L N (i + k) i b.site ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        towerIndex L N (i + k) i (b.site + Pi.single b.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _)
    · have hb : b ∈ s := by
        rw [hs]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ b, hc⟩
      simp only [hb, hc, and_self, ↓reduceIte]
    · have hb : b ∉ s := by
        rw [hs]
        exact fun h ↦ hc (Finset.mem_filter.1 h).2
      simp only [hb, hc, ↓reduceIte]
  have hbps' : ∀ f : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → ℝ,
      blockPairSum (towerIndex L N (i + k) i) f c = ∑ b ∈ s, f b := fun f ↦ by
    rw [hs, blockPairSum_apply]
  obtain ⟨Mc, hMc⟩ : ∃ Mc : ℝ, Mc = C₃ * ((L : ℝ) ^ k * Γa) *
      ((((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * ((L : ℝ) ^ k * Γa)) := ⟨_, rfl⟩
  have hMc0 : 0 ≤ Mc := by
    rw [hMc]
    exact mul_nonneg (mul_nonneg hC₃0 (mul_nonneg (by positivity) hΓa0))
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) hΓa0))
  -- the first-derivative bound of the row of level `0`, in the directions `T δ`
  have hb' : ∀ (z' : LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A)
      (δ : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A), ‖P' z'‖ < e →
      ‖(fderiv ℂ (fun x ↦ towerNewCoordC contourFamily
          (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
          x c') z' - fderiv ℂ (fun x ↦ towerNewCoordC contourFamily
          (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
          x c') 0) (T δ)‖ ≤ Mc * ‖P' z'‖ * ∑ b ∈ s, ‖δ b‖ := by
    intro z' δ hz'
    have k2 := ((G z' (lt_of_eq_of_lt (congrArg norm (hPZ z')).symm hz')).2 (T δ)).2
    rw [← hPZ z', hbps, hbps', ← hΓa, ← hC₃] at k2
    simp only [Nat.sub_zero] at k2
    calc _ ≤ _ := k2
      _ = Mc * ‖P' z'‖ * ∑ b ∈ s, ‖δ b‖ := by rw [hMc]; ring
  have hPTs : ∀ x : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A,
      ‖P' (T x)‖ ≤ ‖fun b ↦ if b ∈ s then x b else 0‖ := fun x ↦ by
    rw [hres x]
    exact hPT x
  have hZs : ‖fun b ↦ if b ∈ s then Z b else 0‖ < e / 2 := by
    have hPZ' : ‖P Z‖ = ‖fun l : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι ↦
        if towerIndex L N (i + k) i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N (i + k) i (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Z l else 0‖ :=
      congrArg norm (funext fun l ↦ hP Z l)
    rw [hres Z, hPZ', he]
    exact hZ.trans_le (le_of_eq (by ring))
  have key := norm_comp_sub_sub_fderiv_zero_apply_le_sum_sq_of_forall_norm_fderiv_sub_le
    (g := (fun x ↦ towerNewCoordC contourFamily
          (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
          x c')) T P' s hMc0 hPTs hd hb' hZs
  have e2 := congrArg (fun f : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A) → A ↦
    f Z - f 0 - fderiv ℂ f 0 Z) hfun
  have hQ2 : 0 ≤ ∑ b ∈ s, ‖Z b‖ ^ 2 := Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  have hLk : 0 ≤ (((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * ((L : ℝ) ^ k) ^ 2 := by positivity
  have hΓ2 : Γa ^ 2 ≤ Γ₀ ^ 2 := pow_le_pow_left₀ hΓa0 hΓaΓ₀ 2
  have hfin : 3 * Mc * ∑ b ∈ s, ‖Z b‖ ^ 2 ≤ 3 * (C₃ * Γ₀ ^ 2) *
      ((((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * ((L : ℝ) ^ k) ^ 2) *
        blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖Z b‖ ^ 2) c := by
    rw [hbps', hMc]
    calc 3 * (C₃ * ((L : ℝ) ^ k * Γa) * ((((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ *
          ((L : ℝ) ^ k * Γa))) * ∑ b ∈ s, ‖Z b‖ ^ 2
        = 3 * (C₃ * Γa ^ 2) * ((((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * ((L : ℝ) ^ k) ^ 2) *
          ∑ b ∈ s, ‖Z b‖ ^ 2 := by ring
      _ ≤ 3 * (C₃ * Γ₀ ^ 2) * ((((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * ((L : ℝ) ^ k) ^ 2) *
          ∑ b ∈ s, ‖Z b‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hΓ2 hC₃0) (by norm_num)) hLk) hQ2
  exact (congrArg norm e2).trans_le (key.trans hfin)

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_pos_forall_pow_mul_mul_inv_pow_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_pos_forall_pow_mul_mul_inv_pow_le

/-- info:
'LatticeGauge.exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_rect_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_rect_plaquette

end LatticeGauge
