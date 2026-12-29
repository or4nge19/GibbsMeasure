/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapCurlForm

/-!
# The size of `A′ − H D(A′)` and of its gradient at the flat background: CMP 102b P5a

T. Bałaban, CMP 102 (1985) 277, (90) (D.md:107–112): the last term of `V(A′)` is
`V₀(A′ − H D(A′))`, whose functional derivative needs the size of the argument and of its
gradient, `|Z|_(−1)` and `|∇Z|_(−2)` for `Z = A′ − H D(A′)` (C.md:13: "`|H B| ≤ B₀ (L^j η)^{-1}
|B|`, `|∇ H B| ≤ B₀ (L^j η)^{-2} |B|` on `Ω_j`", the second half of (46)). At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

* `norm_towerFlatVariationalH_apply_le_of_kernel`: the value and the first differences of `H w`
  at a site from the kernel bounds of (161) and a count with the gain `ℓ(x)⁻¹` (the steps of
  `norm_towerFlatVariationalH_le`, stated pointwise with the gradient);
* `exists_norm_towerFlatVariationalH_apply_le`: `‖(H w)(x, ν)‖ ≤ B ℓ(x)⁻¹ ‖w‖` and
  `‖(H w)(x + e_μ, ν) − (H w)(x, ν)‖ ≤ B ℓ(x)⁻² ‖w‖` with `B`, `ϱ₀` from `d`, `L` only;
* `exists_norm_sub_towerFlatVariationalH_linearizingMap_le` (**P5a**): for `‖A′‖ < a`,
  `‖Z(x, ν)‖ ≤ (1 + B ‖A′‖) ‖A′‖ ℓ(x)⁻¹` and
  `‖Z(x + e_μ, ν) − Z(x, ν)‖ ≤ ‖A′(x + e_μ, ν) − A′(x, ν)‖ + B ‖A′‖² ℓ(x)⁻²`
  (`Z = A′ − H D(A′)`, by (55) `‖D(A′)‖ ≤ 2 K ‖A′‖²`): the gradient of `Z` is that of `A′` up to
  `O(‖A′‖²) ℓ⁻²`. The layered norm controls `A′` and its curl, not its gradient: the gradient of
  `A′` stays as a term (the printed hypothesis of Proposition 4 bounds it, `|∇A′|_(−2) ≤ ε₃`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

section Gradient

/-- **The value and the first differences of `H w` at a site** (CMP 102b C.md:13 at `U = 1`:
"`|H B| ≤ B₀ (L^j η)^{-1} |B|`, `|∇ H B| ≤ B₀ (L^j η)^{-2} |B|` on `Ω_j`"; a REDUCTION to the
kernel bounds of (161), premises `hval`, `hgrad`, and a count with the gain `ℓ(x)⁻¹`, premise
`hcount`, as in `norm_towerFlatVariationalH_le`): on a domain sequence,
`‖(H w)(x, ν)‖ ≤ B₀ C ℓ(x)⁻¹ ‖w‖` and `‖(H w)(x + e_μ, ν) − (H w)(x, ν)‖ ≤ B₀ C ℓ(x)⁻² ‖w‖`.
At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem norm_towerFlatVariationalH_apply_le_of_kernel [FiniteDimensional ℂ A] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (o : List ι) {B₀ C : ℝ} (hB₀ : 0 ≤ B₀)
    (Ψ : (ι → ZMod (towerSize L N K)) →
      Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → ℝ)
    (hΨ : ∀ x c, 0 ≤ Ψ x c)
    (hval : ∀ x ν c, ‖Multiscale.flatVariationalH Unit o L K Ω
        ⟨((x, ν), ()), Or.inl (Finset.mem_univ _)⟩ (c, ())‖ ≤
      B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * Ψ x c *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (hgrad : ∀ x ν μ c, ‖Multiscale.flatVariationalH Unit o L K Ω
        ⟨((x + Pi.single μ 1, ν), ()), Or.inl (Finset.mem_univ _)⟩ (c, ()) -
      Multiscale.flatVariationalH Unit o L K Ω
        ⟨((x, ν), ()), Or.inl (Finset.mem_univ _)⟩ (c, ())‖ ≤
      B₀ * (Multiscale.layerScale L K Ω x)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Ψ x c * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (hcount : ∀ x, ∑ c, ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Ψ x c ≤
      (Multiscale.layerScale L K Ω x)⁻¹ * C)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (x : ι → ZMod (towerSize L N K))
    (ν μ : ι) :
    ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x, ν⟩‖ ≤
        B₀ * C * (Multiscale.layerScale L K Ω x)⁻¹ * ‖w‖ ∧
      ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x + Pi.single μ 1, ν⟩ -
        ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x, ν⟩‖ ≤
        B₀ * C * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ * ‖w‖ := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hℓ (x : ι → ZMod (towerSize L N K)) : 0 ≤ (Multiscale.layerScale L K Ω x)⁻¹ :=
    inv_nonneg.2 (Multiscale.layerScale_pos (NeZero.pos L) x).le
  -- an entry of the kernel times `m_c^d`
  have hent (V B : ℝ) (x : ι → ZMod (towerSize L N K))
      (c : Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω)
      (hV : V ≤ B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * Ψ x c *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) :
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * V ≤
        B * (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Ψ x c) := by
    have hp : (0 : ℝ) < ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι := by positivity
    calc _ ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
          (B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * Ψ x c *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) := mul_le_mul_of_nonneg_left hV hp.le
      _ = B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
            (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Ψ x c) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hp.ne', mul_one]
  -- a row of the kernel against the data
  have hrow (a : (j : Fin (K + 1)) → retainedBonds L N K Ω j → ℂ) (B : ℝ) (hB : 0 ≤ B)
      (x : ι → ZMod (towerSize L N K))
      (ha : ∀ j b, ‖a j b‖ ≤ B * (((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹ *
        Ψ x (retainedLevelBond hΩ j b)))
      (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
      ‖∑ j, ∑ b, a j b • w j b‖ ≤ B * ((Multiscale.layerScale L K Ω x)⁻¹ * C) * ‖w‖ := by
    have hg (c : Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω) :
        0 ≤ B * (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Ψ x c) :=
      mul_nonneg hB (mul_nonneg (by positivity) (hΨ x c))
    calc ‖∑ j, ∑ b, a j b • w j b‖
        ≤ ∑ j, ∑ b : retainedBonds L N K Ω j,
          B * (((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹ *
            Ψ x (retainedLevelBond hΩ j b)) * ‖w‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
          rw [norm_smul]
          exact mul_le_mul (ha j b) ((norm_le_pi_norm (w j) b).trans (norm_le_pi_norm w j))
            (norm_nonneg _) (hg _)
      _ = (∑ j, ∑ b : retainedBonds L N K Ω j,
          B * (((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹ *
            Ψ x (retainedLevelBond hΩ j b))) * ‖w‖ := by
          simp only [Finset.sum_mul]
      _ ≤ (∑ c, B * (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Ψ x c)) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (sum_retainedLevelBond_le hΩ _ hg) (norm_nonneg _)
      _ ≤ B * ((Multiscale.layerScale L K Ω x)⁻¹ * C) * ‖w‖ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcount x) hB)
            (norm_nonneg _)
  constructor
  · rw [towerFlatVariationalH_apply hΩ]
    refine (hrow _ B₀ hB₀ x (fun j b ↦ ?_) w).trans (le_of_eq (by ring))
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    exact hent _ B₀ x (retainedLevelBond hΩ j b) (hval x ν _)
  · rw [towerFlatVariationalH_apply hΩ, towerFlatVariationalH_apply hΩ,
      ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← sub_smul, ← mul_sub]
    refine (hrow _ _ (mul_nonneg hB₀ (hℓ x)) x (fun j b ↦ ?_) w).trans (le_of_eq (by ring))
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    exact hent _ _ x (retainedLevelBond hΩ j b) (hgrad x ν μ _)

variable (A) in
/-- **The value and the gradient of `H w` on a domain sequence** (CMP 102b C.md:13 and (161) at
`U = 1`; the second half of (46)): there are `B ≥ 0` and `ϱ₀`, depending on `d` and `L ≥ 2` only,
such that for every domain sequence with `ϱ ≥ ϱ₀`, every complete axial order and every datum `w`
of the retained rows, `‖(H w)(x, ν)‖ ≤ B ℓ(x)⁻¹ ‖w‖` and
`‖(H w)(x + e_μ, ν) − (H w)(x, ν)‖ ≤ B ℓ(x)⁻² ‖w‖` at every site, direction and step: the
kernel bounds of (161) (`Multiscale.exists_norm_flatVariationalH_le`) and the count (162) with
the gain `ℓ(x)⁻¹` (`Multiscale.sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale`), as in
`exists_rightInverse_towerFlatVariationalH`. At the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed. -/
theorem exists_norm_towerFlatVariationalH_apply_le [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
        (x : ι → ZMod (towerSize L N K)) (ν μ : ι),
        ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x, ν⟩‖ ≤
            B * (Multiscale.layerScale L K Ω x)⁻¹ * ‖w‖ ∧
          ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x + Pi.single μ 1, ν⟩ -
            ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x, ν⟩‖ ≤
            B * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ * ‖w‖ := by
  obtain ⟨B₀, δ₀, ϱ₁, hB₀, hδ₀, H⟩ := Multiscale.exists_norm_flatVariationalH_le ι hL
  obtain ⟨ϱ₂, hϱ₂⟩ := Filter.eventually_atTop.1 (Multiscale.eventually_le_mul_sub_one
    (2 * Fintype.card ι * Real.log L) (by positivity : (0 : ℝ) < δ₀ / 4 / 2))
  have hS := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₀ / 4) (by positivity)
  have h12 : 0 ≤ 1 + 2 / δ₀ := by have := div_pos two_pos hδ₀; linarith
  have hC : 0 ≤ 2 * Fintype.card ι * (L * (1 + 2 / δ₀) *
      Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 4)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h12) hS.le)
  refine ⟨B₀ * (2 * Fintype.card ι * (L * (1 + 2 / δ₀) *
      Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 4))), mul_nonneg hB₀ hC,
    max ϱ₁ (max ϱ₂ 2), fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' w x ν μ ↦ ?_⟩
  have hϱ1 : ϱ₁ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : ϱ₂ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ3 : (1 : ℝ) < ϱ := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
    linarith
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  obtain ⟨-, -, hker⟩ := H ϱ hϱ1 (towerSize L N K) K Ω o hgeom ho ho' hsep
  refine norm_towerFlatVariationalH_apply_le_of_kernel hΩ o hB₀ _ (fun _ _ ↦ (Real.exp_pos _).le)
    (fun x ν c ↦ (hker x ν c).1) (fun x ν μ c ↦ (hker x ν c).2 μ) (fun x ↦ ?_) w x ν μ
  refine le_trans (Finset.sum_le_sum fun c _ ↦ ?_)
    (Multiscale.sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale hgeom hϱ3 hsep hδ₀
      (hϱ₂ ϱ hϱ2) x)
  refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le ?_)
    (by positivity)
  exact le_add_of_nonneg_left (Multiscale.layerDist_nonneg (Nat.cast_nonneg L) _ _)

/-- **CMP 102b P5a: the size of `Z = A′ − H D(A′)` and of its gradient** (D.md:107–112, (90): the
argument of `V₀`; (55), C.md:13; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): there are `a > 0`, `B ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2`
and `A` only, such that for every tower with `2 (R + 1) ≤ L N`, every depth, every domain sequence
with `ϱ ≥ ϱ₀`, every complete axial order and every `A′` of the layered ball of radius `a`, with
`D` the linearising map of (0.4) and `Z = A′ − H D(A′)`:
`‖Z(x, ν)‖ ≤ (1 + B ‖A′‖) ‖A′‖ ℓ(x)⁻¹` and
`‖Z(x + e_μ, ν) − Z(x, ν)‖ ≤ ‖A′(x + e_μ, ν) − A′(x, ν)‖ + B ‖A′‖² ℓ(x)⁻²` at every site `x`,
direction `ν` and step `μ` — the print's `|Z|_(−1) ≤ O(1) ε₃` and
`|∇Z|_(−2) ≤ |∇A′|_(−2) + O(1) ε₃²` (the gradient of `A′` is not controlled by the layered
norm and stays as a term). Inputs: `exists_norm_towerFlatVariationalH_apply_le`, (55) through
T1 (`isLayeredChart_structureNewCoordC`, `‖D(A′)‖ ≤ 2 K ‖A′‖²`).
The first inequalities of CMP 102b (57) and (58) (C.md:93, :99) at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed — with the layered norm
of `A′` in place of `|A′|_(−1)`; `exists_norm_towerFlatVariationalH_apply_le` is both halves of
(46) (C.md:17). This is the size of the argument of `V₀` in (90); no term of (90) is estimated. -/
theorem exists_norm_sub_towerFlatVariationalH_linearizingMap_le [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν μ : ι),
          ‖ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
              (towerFlatLinearizingMap A L K N Ω o A')) ⟨x, ν⟩‖ ≤
            (1 + B * ‖A'‖) * ‖A'‖ * (Multiscale.layerScale L K Ω x)⁻¹ ∧
          ‖ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
              (towerFlatLinearizingMap A L K N Ω o A')) ⟨x + Pi.single μ 1, ν⟩ -
            ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
              (towerFlatLinearizingMap A L K N Ω o A')) ⟨x, ν⟩‖ ≤
            ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ +
              B * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ := by
  obtain ⟨BH, hBH, ϱH, HH⟩ := exists_norm_towerFlatVariationalH_apply_le (ι := ι) A hL
  obtain ⟨ρc, hρc, M, hM, η, hη, ϱc, Hc⟩ := isLayeredChart_structureNewCoordC (ι := ι) A L hL
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 24 * M / ρc ^ 2 := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  refine ⟨min (ρc / 8) (1 / (4 * Kc * η + 1)), lt_min (by linarith) (by positivity),
    BH * (2 * Kc), by positivity, max ϱH ϱc,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' x ν μ ↦ ?_⟩
  have hA'b : A' ∈ Metric.ball (0 : ScaledSup (layerCurlScaling A L K N Ω))
      (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))) := by
    rw [← hKc]
    exact mem_ball_zero_iff.2 hA'
  have hch := (Hc ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho').1
  obtain ⟨-, hDB⟩ := hch.linearizingMap_spec
  have hDle : ‖towerFlatLinearizingMap A L K N Ω o A'‖ ≤ 2 * Kc * ‖A'‖ ^ 2 := by
    rw [hKc]
    exact (hDB A' hA'b).2.1
  obtain ⟨h1, h2⟩ := HH ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ o ho ho'
    (towerFlatLinearizingMap A L K N Ω o A') x ν μ
  have hX : ‖ScaledSup.toFun A' ⟨x, ν⟩‖ ≤ ‖A'‖ * (Multiscale.layerScale L K Ω x)⁻¹ :=
    ((CurlNorm.norm_le_iff (norm_nonneg A')).1 le_rfl).1 ⟨x, ν⟩
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) x
  have hA0 := norm_nonneg A'
  have hi1 : 0 ≤ BH * (Multiscale.layerScale L K Ω x)⁻¹ := by positivity
  have hi2 : 0 ≤ BH * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ := by positivity
  simp only [ScaledSup.toFun_sub, Pi.sub_apply]
  constructor
  · calc ‖ScaledSup.toFun A' ⟨x, ν⟩ - ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
          (towerFlatLinearizingMap A L K N Ω o A')) ⟨x, ν⟩‖
        ≤ ‖A'‖ * (Multiscale.layerScale L K Ω x)⁻¹ + BH * (Multiscale.layerScale L K Ω x)⁻¹ *
            (2 * Kc * ‖A'‖ ^ 2) :=
          (norm_sub_le _ _).trans (add_le_add hX (h1.trans
            (mul_le_mul_of_nonneg_left hDle hi1)))
      _ = (1 + BH * (2 * Kc) * ‖A'‖) * ‖A'‖ * (Multiscale.layerScale L K Ω x)⁻¹ := by ring
  · have e : ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ -
          ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (towerFlatLinearizingMap A L K N Ω o A')) ⟨x + Pi.single μ 1, ν⟩ -
          (ScaledSup.toFun A' ⟨x, ν⟩ - ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (towerFlatLinearizingMap A L K N Ω o A')) ⟨x, ν⟩) =
        (ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩) -
          (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (towerFlatLinearizingMap A L K N Ω o A')) ⟨x + Pi.single μ 1, ν⟩ -
          ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (towerFlatLinearizingMap A L K N Ω o A')) ⟨x, ν⟩) := by abel
    rw [e]
    calc _ ≤ ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ +
          BH * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ * (2 * Kc * ‖A'‖ ^ 2) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (h2.trans
            (mul_le_mul_of_nonneg_left hDle hi2)))
      _ = _ := by ring

end Gradient

end LatticeGauge
