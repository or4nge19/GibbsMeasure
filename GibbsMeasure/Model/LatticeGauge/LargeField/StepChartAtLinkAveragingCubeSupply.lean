/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtLinkAveragingLocalGaugeAssembly
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeWitnessCurved

/-!
# CMP 98 Proposition 5 in the form CMP 102b (72) at a field of the cube of every retained row

AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD:
here the link-small field of the row `(j, c)` is `exp (i X)`, `X` Hermitian AT THE SCALE OF THE
CONE, links at most `L^{-(K-j)} s` and curls at most `L^{-2(K-j)} s`: the print's (3.35) in
lattice units (T. Bałaban, CMP 99 (1985) 389, (3.35), PDF p. 396: a gauge `u` on a cube `□` of
index `j' = K - j` with `U^u = e^{iηA}` and `|A| < O(1) M α₀ (L^{j'} η)^{-1}`,
`|∇^η A| < O(1) M α₀ (L^{j'} η)^{-2}` on `□`). WEAKER THAN THE PRINT: `X` is a field of the WHOLE
torus with these bounds (the print bounds the field of the cube on `□` only; its extension to the
torus with these bounds is not given here); the plain lattice curl for `∇^η`; that a cube of
(3.35) contains the cone of the row is the premise `U^u = exp (i X)` on the fine links of the cone;
the constants depend on `d`, `L` and the algebra `A`.

From the level `j` on, the averaged fields of `exp (i X)` are `exp (i Y_m)`, `Y_m` the chain of
coarse logarithms (CMP 98 (127)), Hermitian with links at most `L^{-(m-j)} C s`, and the loops of
these levels are near `1` (`exists_levelLogCN_levelHypothesis_of_le`); a plaquette of `exp (i Y_m)`
is then within `8 L^{-(m-j)} C s` of `1`, a bound PER ROW whose sum over the levels of the cone is
at most `8 C s`. One bound per LEVEL for all rows would be of order `C s / L` at every level that
has rows of the level below it, and its sum grows with the depth; so the plaquette bound is taken
per row (`IsStepChartAt.isLayeredLinkAveraging_structureNewCoordC_at_of_localGauge_rowwise`).

* `fieldStar_levelLogCN_of_norm_lt_of_le` — the chain is Hermitian from a level on.
* `exists_levelLogCN_levelHypothesis_of_le` — the level supply from a level on.
* `pow_sub_mul_inv_pow_sub_eq_inv_pow`, `sum_Ico_ite_inv_pow_le` — the scales of a cone.
* `norm_plaquetteHolonomy_expField_sub_one_le_eight_mul` — a plaquette of a link-small field.
* `IsStepChartAt.isLayeredLinkAveraging_structureNewCoordC_at_of_localGauge_rowwise` — the
  assembly with a plaquette bound per row.
* `exists_isLayeredLinkAveraging_structureNewCoordC_of_cubeField` — the instance at (0.4).
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The chain of the coarse logarithms of a Hermitian field is Hermitian from a level on**
(AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD:
the levels of the cone of a row are read; `fieldStar_levelLogCN_of_norm_lt` reads every level): if
`coarseLogC` commutes with the adjoint on the ball of radius `R` of every torus and the levels
`i ≤ j ≤ K` of `levelLogCN Z` lie in that ball, every level `m ∈ [i, K]` of a fine field with
`Z⋆ = Z` is Hermitian. The levels below `i` are not read. -/
theorem fieldStar_levelLogCN_of_norm_lt_of_le {L N K : ℕ} [NeZero L] [NeZero N] {R : ℝ}
    (hR : ∀ (M : ℕ) [NeZero M], ∀ W ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) R,
      coarseLogC L M (fieldStar W) = fieldStar (coarseLogC L M W))
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (hZ : fieldStar Z = Z) {i : ℕ}
    (hb : ∀ j, i ≤ j → j ≤ K → ‖levelLogCN A L N K Z j‖ < R) {m : ℕ} (him : i ≤ m)
    (hm : m ≤ K) :
    fieldStar (levelLogCN A L N K Z m) = levelLogCN A L N K Z m := by
  revert him
  induction hm using Nat.decreasingInduction with
  | self =>
    intro _
    rw [levelLogCN_self]
    exact hZ
  | of_succ m hmK ih =>
    intro him
    rw [levelLogCN_of_lt Z hmK]
    have h := hR (towerSize L N m) (levelLogCN A L N K Z (m + 1))
      (mem_ball_zero_iff.2 (hb (m + 1) (by omega) hmK))
    exact h.symm.trans (congrArg (coarseLogC L (towerSize L N m)) (ih (by omega)))

variable (A) in
/-- **The level supply from a level on, at the scale of the cone** (AT BACKGROUNDS THAT ARE GAUGE
EQUIVALENT, ON THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD: here the field `exp (i X)`
itself, read from the level `i` on). CMP 98 (127), extract D l.147–149, with the chain of coarse
logarithms and Proposition 1, at the scale `L^{K-i} η ≤ 1` of a cube of (3.35) of index `K - i`
(CMP 99 (1985) 389, PDF p. 396: `η = L^{-(K-i)}`, `s = O(1) M α₀`). WEAKER THAN THE PRINT: `X` is
a field of the whole torus, Hermitian, with links at most `η s` and curls at most `η² s` (the
print: the field of the cube, on the cube only); the plain curl; `C`, `ρ`, `s₀` depend on `d`,
`L` and `A`. BINDERS: `C`, `ρ`, `s₀` first, then the torus `N`, the depth `K`, the level `i`, the
scale `η`, the field `X` and `s`. For `2 ≤ L` and finite-dimensional `A`, at every level
`m ∈ [i, K]` the averaged field of `exp (i X)` is `exp (i Y_m)`, `Y_m = levelLogCN X m` Hermitian
with links at most `L^{K-m} η C s`, and the loops read by every level `i ≤ i' < K` are within `ρ`
of `1`, a ball on which `log` is `i` times the argument. At `i = 0`, `η = L^{-K}` these are clauses
of `exists_levelLogCN_levelHypothesis`; the levels below `i` are not read. -/
theorem exists_levelLogCN_levelHypothesis_of_le [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ C ≥ 0, ∃ ρ > 0, (∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) ∧
      ∃ s₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (i : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ (K - i) * η ≤ 1 →
      ∀ (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) (s : ℝ), 0 < s →
      s ≤ s₀ → (∀ l, ‖(X l : A)‖ ≤ η * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (X l : A)) p‖ ≤ η ^ 2 * s) →
      (∀ m, i ≤ m → m ≤ K →
        Unitary.toUnits ∘ levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X l)) m =
          expField (levelLogCN A L N K (fun l ↦ (X l : A)) m) ∧
        fieldStar (levelLogCN A L N K (fun l ↦ (X l : A)) m) =
          levelLogCN A L N K (fun l ↦ (X l : A)) m ∧
        ∀ l, ‖levelLogCN A L N K (fun l ↦ (X l : A)) m l‖ ≤ (L : ℝ) ^ (K - m) * η * (C * s)) ∧
      ∀ i', i ≤ i' → i' < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i')) ι,
        ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X l)) (i' + 1))
          (torusBlockCenter L (towerSize L N i') c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ := by
  obtain ⟨rC, hrC, C, hC, Hch⟩ := exists_norm_levelLogCN_le_level (ι := ι) A L hL
  obtain ⟨τB, hτB, HB⟩ := exists_toUnits_levelFieldN_eq (ι := ι) A L
  obtain ⟨Rs, hRs, HR⟩ := exists_ball_coarseLogC_fieldStar (ι := ι) (A := A) L
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_localLog_coe_unitary A)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨x₀, hx₀, hx₀ρ⟩ := exists_pos_lt_of_continuous
    (f := fun x ↦ Real.exp ((2 * Fintype.card ι * L + 2 * L) * x) - 1) (by fun_prop) (by simp) hρ
  have hx₀ρ' : Real.exp ((2 * Fintype.card ι * L + 2 * L) * x₀) - 1 < ρ := hx₀ρ
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨C, hC, ρ, hρ, fun u hu ↦ hball (u : A) (by rwa [Metric.mem_ball, dist_eq_norm]) u rfl,
    min (min rC (Rs / (2 * (C + 1)))) (min (τB / (C + 1)) (x₀ / (C + 1))),
    lt_min (lt_min hrC (by positivity)) (lt_min (by positivity) (by positivity)),
    fun N K _ hN i η hη hσ X s hs hss hXl hXc ↦ ?_⟩
  have hs1 : s ≤ rC := hss.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsR : s ≤ Rs / (2 * (C + 1)) := hss.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsτ : s ≤ τB / (C + 1) := hss.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsx : s ≤ x₀ / (C + 1) := hss.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCsR : C * s < Rs := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))).1 hsR
    nlinarith
  have hCsτ : C * s ≤ τB := by
    have h := (le_div_iff₀ hC1).1 hsτ
    nlinarith
  have hCsx : C * s ≤ x₀ := by
    have h := (le_div_iff₀ hC1).1 hsx
    nlinarith
  have hσm : ∀ m, i ≤ m → (L : ℝ) ^ (K - m) * η ≤ 1 := fun m hm ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega : K - m ≤ K - i)) hη.le).trans
      hσ
  have hch : ∀ m, i ≤ m → m ≤ K → ∀ l, ‖levelLogCN A L N K (fun l ↦ (X l : A)) m l‖ ≤
      (L : ℝ) ^ (K - m) * η * (C * s) := fun m him hm l ↦
    Hch N hN K η hη (fun l ↦ (X l : A)) s hs hs1 hXl hXc m hm (hσm m him) l
  have hchC : ∀ m, i ≤ m → m ≤ K → ∀ l, ‖levelLogCN A L N K (fun l ↦ (X l : A)) m l‖ ≤ C * s :=
    fun m him hm l ↦ (hch m him hm l).trans
      (mul_le_of_le_one_left (mul_nonneg hC hs.le) (hσm m him))
  have hX : fieldStar (fun l ↦ (X l : A)) = fun l ↦ (X l : A) := by
    funext l
    simp only [fieldStar_apply, selfAdjoint.star_val_eq]
  have hU : Unitary.toUnits ∘ (fun l ↦ selfAdjoint.expUnitary (X l)) =
      expField (fun l ↦ (X l : A)) := by
    funext l
    refine Units.ext ?_
    simp only [Function.comp_apply, Unitary.val_toUnits_apply, selfAdjoint.expUnitary_coe,
      coe_expField]
  have hlev : ∀ m, i ≤ m → m ≤ K →
      Unitary.toUnits ∘ levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X l)) m =
        expField (levelLogCN A L N K (fun l ↦ (X l : A)) m) := fun m him hm ↦
    HB N K (fun l ↦ selfAdjoint.expUnitary (X l)) (levelLogCN A L N K (fun l ↦ (X l : A)))
      (by rw [levelLogCN_self]; exact hU) i (fun j _ hj ↦ levelLogCN_of_lt _ hj)
      (fun j hij hj l ↦ (hchC j hij hj l).trans hCsτ) m him hm
  have hherm : ∀ m, i ≤ m → m ≤ K → fieldStar (levelLogCN A L N K (fun l ↦ (X l : A)) m) =
      levelLogCN A L N K (fun l ↦ (X l : A)) m := fun m him hm ↦
    fieldStar_levelLogCN_of_norm_lt_of_le HR _ hX (fun j hij hj ↦
      ((pi_norm_le_iff_of_nonneg (mul_nonneg hC hs.le)).2 (hchC j hij hj)).trans_lt hCsR) him hm
  have hR0 : (0 : ℝ) ≤ 2 * Fintype.card ι * L + 2 * L := by positivity
  have hρ' : Real.exp ((2 * Fintype.card ι * L + 2 * L) * (C * s)) - 1 < ρ := by
    have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hCsx hR0)
    linarith
  exact ⟨fun m him hm ↦ ⟨hlev m him hm, hherm m him hm, hch m him hm⟩,
    norm_loop_sub_one_lt_of_toUnits_levelFieldN_eq (fun l ↦ selfAdjoint.expUnitary (X l))
      (levelLogCN A L N K (fun l ↦ (X l : A))) (mul_nonneg hC hs.le) hlev hchC hρ'⟩

/-- **The scale of a level of a cone**: `L^{K-m} (L^{K-j})⁻¹ = L^{-(m-j)}` for `j ≤ m ≤ K`. -/
theorem pow_sub_mul_inv_pow_sub_eq_inv_pow {L : ℝ} (hL : L ≠ 0) {j m K : ℕ} (hjm : j ≤ m)
    (hmK : m ≤ K) : L ^ (K - m) * (L ^ (K - j))⁻¹ = L⁻¹ ^ (m - j) := by
  rw [show K - j = (K - m) + (m - j) by omega, pow_add, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hL), one_mul, inv_pow]

/-- **The plaquette bounds of a cone, summed over its levels**: for `2 ≤ L`, `0 ≤ a` and levels
`j`, `i`, `∑_{i ≤ l < K} [j < l + 1] 8 L^{-(l + 1 - j)} a ≤ 8 a` (a geometric sum of ratio
`1 / L`, the levels at or below `j` contributing `0`). -/
theorem sum_Ico_ite_inv_pow_le {L : ℝ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 ≤ a) (j i K : ℕ) :
    ∑ l ∈ Ico i K, (if j < l + 1 then 8 * (L⁻¹ ^ (l + 1 - j) * a) else 0) ≤ 8 * a := by
  have hL0 : 0 < L := by linarith
  have hx0 : 0 ≤ L⁻¹ := inv_nonneg.2 hL0.le
  have hx1 : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hxh : L⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hL
  have hnn : ∀ l, 0 ≤ (if j < l + 1 then 8 * (L⁻¹ ^ (l + 1 - j) * a) else 0) := fun l ↦ by
    split_ifs <;> positivity
  have hg : ∑ n ∈ range (K - j), L⁻¹ ^ n ≤ 1 / (1 - L⁻¹) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := K - j) hx0 hx1
    rwa [← range_eq_Ico, pow_zero] at h
  have h1x : 0 < 1 - L⁻¹ := by linarith
  have hgeom : ∑ l ∈ Ico j K, L⁻¹ ^ (l + 1 - j) ≤ 1 := by
    rw [sum_Ico_eq_sum_range]
    have e : ∀ n ∈ range (K - j), L⁻¹ ^ (j + n + 1 - j) = L⁻¹ * L⁻¹ ^ n := fun n _ ↦ by
      rw [show j + n + 1 - j = n + 1 by omega, pow_succ']
    rw [sum_congr rfl e, ← mul_sum]
    calc L⁻¹ * ∑ n ∈ range (K - j), L⁻¹ ^ n ≤ L⁻¹ * (1 / (1 - L⁻¹)) :=
          mul_le_mul_of_nonneg_left hg hx0
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one h1x]
          linarith
  calc ∑ l ∈ Ico i K, (if j < l + 1 then 8 * (L⁻¹ ^ (l + 1 - j) * a) else 0)
      ≤ ∑ l ∈ range K, (if j < l + 1 then 8 * (L⁻¹ ^ (l + 1 - j) * a) else 0) :=
        sum_le_sum_of_subset_of_nonneg (fun l hl ↦ mem_range.2 (mem_Ico.1 hl).2)
          fun l _ _ ↦ hnn l
    _ = ∑ l ∈ Ico j K, (if j < l + 1 then 8 * (L⁻¹ ^ (l + 1 - j) * a) else 0) := by
        refine (sum_subset (fun l hl ↦ mem_range.2 (mem_Ico.1 hl).2) fun l hl hl' ↦ ?_).symm
        have hlj : ¬ (j < l + 1) := fun h ↦ hl' (mem_Ico.2 ⟨by omega, mem_range.1 hl⟩)
        simp only [hlj, ↓reduceIte]
    _ = 8 * a * ∑ l ∈ Ico j K, L⁻¹ ^ (l + 1 - j) := by
        rw [mul_sum]
        refine sum_congr rfl fun l hl ↦ ?_
        have hlj : j < l + 1 := by have := (mem_Ico.1 hl).1; omega
        simp only [hlj, ↓reduceIte]
        ring
    _ ≤ 8 * a * 1 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 8 * a := mul_one _

omit [Fintype ι] in
/-- **A plaquette of a link-small field** (AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD
CONE OF THE ROW, TO A LINK-SMALL FIELD: the level fields `exp (i Y_m)` of the cone): if every link
of `Y` has norm at most `δ`, `0 ≤ δ` and `4 δ ≤ 1`, every plaquette of `exp (i Y)` is within
`8 δ` of `1` (`norm_pathHolonomy_expField_sub_one_le` along the four links, `|e^x − 1| ≤ 2 |x|`
for `|x| ≤ 1`). Plaquettes far below the links (the curvature bound of Proposition 1) are not
used here. -/
theorem norm_plaquetteHolonomy_expField_sub_one_le_eight_mul {M : ℕ}
    (Y : LatticeLink (ι → ZMod M) ι → A) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : 4 * δ ≤ 1)
    (hY : ∀ l, ‖Y l‖ ≤ δ) (p : LatticePlaquette (ι → ZMod M) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤ 8 * δ := by
  rw [plaquetteHolonomy_eq_pathHolonomy]
  refine (norm_pathHolonomy_expField_sub_one_le (Pi.single · 1) Y p.site (plaquetteWord p)
    hY).trans ?_
  have hlen : ((plaquetteWord p).length : ℝ) = 4 := by simp [plaquetteWord]
  rw [hlen]
  have h4 : |4 * δ| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact hδ1
  calc Real.exp (4 * δ) - 1 ≤ |Real.exp (4 * δ) - 1| := le_abs_self _
    _ ≤ 2 * |4 * δ| := Real.abs_exp_sub_one_le h4
    _ = 8 * δ := by
        rw [abs_of_nonneg (by positivity)]
        ring

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The assembly with one gauge per cone and a plaquette bound per row** (CMP 98 Proposition 5 in
the form CMP 102b (72), extract D l.329–379, extract C l.195; AT BACKGROUNDS THAT ARE GAUGE
EQUIVALENT, ON THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD: the print's regular backgrounds
(CMP 99b (3.35)) are of this kind on each cube; the supply of the gauge from (3.35) is owed).
WEAKER THAN THE PRINT: as `isLayeredLinkAveraging_structureNewCoordC_at_of_localGauge`, every
retained row `(j, c)` with its own gauge `g j c`, link-small field `V j c` (`U^{g j c} = V j c` on
the fine links of the cone of `c`), level fields `Y j c` (`h0`, `hY`, `hp` at `V j c` on the cone)
and here its own plaquette bounds `α j c m ≥ 0` with `Λ_i ≤ P L^{K-i}` for the products of the row;
`log` commutes with conjugation on the ball `ρc` (`hconj`) and `e^{2·2(d+1)L(2 P L ρT + r₀)} − 1 <
ρc`; a contour choice; the constant `C₃ L P²`; the column form. Under these premises the retained
rows `structureNewCoordC F U (retainedBonds …)` of the composite at `U` satisfy
`IsLayeredLinkAveraging … ρT (C₃ L P²)` and are differentiable at every field of the layered ball
of radius `ρT`. -/
theorem isLayeredLinkAveraging_structureNewCoordC_at_of_localGauge_rowwise
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) (hF : IsContourChoice F) {N K Mc : ℕ} [NeZero N] (hN : M₀ ≤ N) {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (g : (j : Fin (K + 1)) → retainedBonds L N K Ω j → (ι → ZMod (towerSize L N K)) →
      unitary A)
    (V : (j : Fin (K + 1)) → retainedBonds L N K Ω j →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Y : (j : Fin (K + 1)) → retainedBonds L N K Ω j → (m : ℕ) →
      LatticeLink (ι → ZMod (towerSize L N m)) ι → A)
    (α : (j : Fin (K + 1)) → retainedBonds L N K Ω j → ℕ → ℝ)
    (hα : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) m, 0 < m → m ≤ K → 0 ≤ α j c m)
    {P : ℝ} (hΛ : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (i : ℕ), i ≤ K →
      ∏ l ∈ Ico i K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α j c (l + 1))) ≤
        P * (L : ℝ) ^ (K - i))
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {C₃ ρT : ℝ}
    (hC₃ : C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2)
    (hρT0 : 0 < ρT) (hρT1 : 8 * (8 * B / r ^ 2) * P * ρT ≤ 1) (hρT2 : 8 * P * L * ρT ≤ r)
    (hρT3 : C₃ * P * L * ρT ≤ 1) (hρT4 : L * ρT ≤ ρ₁) {ρc : ℝ}
    (hconj : ∀ a : A, ‖a - 1‖ < ρc → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρc →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (hlog : Real.exp (2 * (2 * (Fintype.card ι + 1) * L) * (2 * P * L * ρT + r₀)) - 1 < ρc)
    (hV : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      (towerIndex L N K j l.site = c.1.site ∨
        towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (g j c) U l = V j c l)
    (h0 : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (m : ℕ), (j : ℕ) ≤ m → m ≤ K →
      ∀ c' : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c'.site = c.1.site ∨
          towerIndex L N m j c'.site = c.1.site + Pi.single c.1.dir 1) ∧
        (towerIndex L N m j (c'.site + Pi.single c'.dir 1) = c.1.site ∨
          towerIndex L N m j (c'.site + Pi.single c'.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
      towerNewAverageUnits F (V j c) (Unitary.toUnits ∘ V j c) m c' =
        Unitary.toUnits (levelFieldN A L N K (V j c) m c'))
    (hY : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (m : ℕ), (j : ℕ) < m → m ≤ K →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j l.site = c.1.site ∨
          towerIndex L N m j l.site = c.1.site + Pi.single c.1.dir 1) ∧
        (towerIndex L N m j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N m j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
      Unitary.toUnits (levelFieldN A L N K (V j c) m l) = expField (Y j c m) l ∧
        star (Y j c m l) = Y j c m l ∧ ‖Y j c m l‖ ≤ r₀)
    (hp : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (m : ℕ), (j : ℕ) < m → m ≤ K →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c.1.site ∨
        towerIndex L N m j x = c.1.site + Pi.single c.1.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y j c m)) p : Aˣ) : A) - 1‖ ≤ α j c m) :
    IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρT (C₃ * L * P ^ 2) ∧
      ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρT,
        DifferentiableAt ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z := by
  have hrow := fun (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
      (z₀ : ScaledSup (layerCurlScaling A L K N Ω)) (hz₀ : ‖z₀‖ < ρT) ↦
    hS.norm_fderiv_sub_towerNewCoordC_row_le_of_localGauge hC hL hF hN hΩ hϱ U (g j c) (V j c)
      (Y j c) (α j c) (hα j c) (hΛ j c) hρ₁ hC₃ hρT0 hρT1 hρT2 hρT3 hρT4 hconj hlog
      (Nat.lt_succ_iff.1 j.2) c.1 (mem_retainedBonds.1 c.2).1 (hV j c) (h0 j c) (hY j c)
      (hp j c) hz₀
  have hdiff : ∀ z₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖z₀‖ < ρT →
      ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
      DifferentiableAt ℂ (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun z) j c) z₀ :=
    fun z₀ hz₀ j c ↦ (hrow j c z₀ hz₀).1
  have h00 : ‖(0 : ScaledSup (layerCurlScaling A L K N Ω))‖ < ρT := by
    rw [norm_zero]
    exact hρT0
  refine ⟨fun z hz j c l u ↦ ?_, fun z hz ↦ differentiableAt_pi.2 fun j ↦
    differentiableAt_pi.2 fun c ↦ hdiff z (mem_ball_zero_iff.1 hz) j c⟩
  have hz' : ‖z‖ < ρT := mem_ball_zero_iff.1 hz
  rw [fderiv_apply_apply_of_differentiableAt (hdiff z hz'),
    fderiv_apply_apply_of_differentiableAt (hdiff 0 h00)]
  exact (hrow j c z hz').2 l u

end IsStepChartAt

/-- **A radius below the constants of the bundle**: for `K₂, P, C₃ ≥ 0` and `L, r, ρ₁, x₀ > 0`
there is `ρT > 0` with `8 K₂ P ρT ≤ 1`, `8 P L ρT ≤ r`, `C₃ P L ρT ≤ 1`, `L ρT ≤ ρ₁` and
`2 P L ρT ≤ x₀ / 2` (the minimum of the five quotients). -/
theorem exists_pos_radius_of_bundleConstants {K₂ P L C₃ r ρ₁ x₀ : ℝ} (hK₂ : 0 ≤ K₂)
    (hP : 0 ≤ P) (hL : 0 < L) (hC₃ : 0 ≤ C₃) (hr : 0 < r) (hρ₁ : 0 < ρ₁) (hx₀ : 0 < x₀) :
    ∃ ρT > 0, 8 * K₂ * P * ρT ≤ 1 ∧ 8 * P * L * ρT ≤ r ∧ C₃ * P * L * ρT ≤ 1 ∧
      L * ρT ≤ ρ₁ ∧ 2 * P * L * ρT ≤ x₀ / 2 := by
  have hPL : 0 ≤ P * L := mul_nonneg hP hL.le
  have hpos1 : 0 < 8 * K₂ * P + 1 := by nlinarith [mul_nonneg hK₂ hP]
  have hpos2 : 0 < 8 * P * L + 1 := by nlinarith
  have hpos3 : 0 < C₃ * P * L + 1 := by nlinarith [mul_nonneg (mul_nonneg hC₃ hP) hL.le]
  have hpos4 : 0 < 4 * P * L + 1 := by nlinarith
  obtain ⟨ρT, hρT⟩ : ∃ ρT : ℝ, ρT = min (min (1 / (8 * K₂ * P + 1)) (r / (8 * P * L + 1)))
      (min (1 / (C₃ * P * L + 1)) (min (ρ₁ / L) (x₀ / (4 * P * L + 1)))) := ⟨_, rfl⟩
  have h1 : ρT ≤ 1 / (8 * K₂ * P + 1) := hρT ▸ (min_le_left _ _).trans (min_le_left _ _)
  have h2 : ρT ≤ r / (8 * P * L + 1) := hρT ▸ (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ρT ≤ 1 / (C₃ * P * L + 1) := hρT ▸ (min_le_right _ _).trans (min_le_left _ _)
  have h4 : ρT ≤ ρ₁ / L :=
    hρT ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h5 : ρT ≤ x₀ / (4 * P * L + 1) :=
    hρT ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρT0 : 0 < ρT := by
    rw [hρT]
    exact lt_min (lt_min (one_div_pos.2 hpos1) (div_pos hr hpos2))
      (lt_min (one_div_pos.2 hpos3) (lt_min (div_pos hρ₁ hL) (div_pos hx₀ hpos4)))
  refine ⟨ρT, hρT0, ?_, ?_, ?_, ?_, ?_⟩
  · have h' := (le_div_iff₀ hpos1).1 h1
    nlinarith
  · have h' := (le_div_iff₀ hpos2).1 h2
    nlinarith
  · have h' := (le_div_iff₀ hpos3).1 h3
    nlinarith
  · have h' := (le_div_iff₀ hL).1 h4
    linarith
  · have h' := (le_div_iff₀ hpos4).1 h5
    nlinarith

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The assembly at a field of the cube of every retained row, at given constants** (CMP 98
Proposition 5 in the form CMP 102b (72), extract D l.329–379, extract C l.195; AT BACKGROUNDS THAT
ARE GAUGE EQUIVALENT, ON THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD: here the field of the
row is `exp (i X j c)`, `X j c` Hermitian at the scale of the cone). REDUCTION, premise named
first: `hsup`, at every row the conclusion of `exists_levelLogCN_levelHypothesis_of_le` from the
level of the row on at the scale `η = L^{-(K-j)}` (the level fields `exp (i Y_m)`, `Y_m` Hermitian
with links at most `L^{K-m} η C s`, the loops of these levels within `ρa`); it is discharged in
`exists_isLayeredLinkAveraging_structureNewCoordC_of_cubeField`. WEAKER THAN THE PRINT: as
`isLayeredLinkAveraging_structureNewCoordC_at_of_localGauge_rowwise` with, at every row, the gauge
`u j c`, the link-small field `exp (i X j c)` (`U^{u j c} = exp (i X j c)` on the fine links of the
cone of `c`), `Y_m = levelLogCN (X j c) m`, `h0` from the loops
(`towerNewAverageUnits_toUnits_apply_of_cone`) and the plaquette bounds per row
`α j c m = 8 L^{-(m-j)} C s` (`norm_plaquetteHolonomy_expField_sub_one_le_eight_mul`), whose sum
over the levels is at most `8 C s` (`sum_Ico_ite_inv_pow_le`); `C s ≤ r₀`, `4 C s ≤ 1`. -/
theorem isLayeredLinkAveraging_structureNewCoordC_at_of_cubeField
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) (hF : IsContourChoice F) {N K Mc : ℕ} [NeZero N] (hN : M₀ ≤ N) {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (u : (j : Fin (K + 1)) → retainedBonds L N K Ω j → (ι → ZMod (towerSize L N K)) →
      unitary A)
    (X : (j : Fin (K + 1)) → retainedBonds L N K Ω j →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
    {s Cl ρa : ℝ} (hCs0 : 0 ≤ Cl * s) (hCsr : Cl * s ≤ r₀) (hCs4 : 4 * (Cl * s) ≤ 1)
    (hρa : 0 < ρa) (harg : ∀ v : unitary A, ‖(v : A) - 1‖ < ρa →
      localLog ℂ A v = I • (Unitary.argSelfAdjoint v : A))
    (hsup : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
      (∀ m, (j : ℕ) ≤ m → m ≤ K →
        Unitary.toUnits ∘ levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X j c l)) m =
          expField (levelLogCN A L N K (fun l ↦ (X j c l : A)) m) ∧
        fieldStar (levelLogCN A L N K (fun l ↦ (X j c l : A)) m) =
          levelLogCN A L N K (fun l ↦ (X j c l : A)) m ∧
        ∀ l, ‖levelLogCN A L N K (fun l ↦ (X j c l : A)) m l‖ ≤
          (L : ℝ) ^ (K - m) * ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ * (Cl * s)) ∧
      ∀ i', (j : ℕ) ≤ i' → i' < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N i')) ι,
        ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X j c l)) (i' + 1))
          (torusBlockCenter L (towerSize L N i') c'.site)
          (blockLoopWord L c'.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρa)
    {P : ℝ} (hP : Real.exp (2 * Fintype.card ι * (C₁' * (8 * (Cl * s))) / L) ≤ P)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {C₃ ρT : ℝ}
    (hC₃ : C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2)
    (hρT0 : 0 < ρT) (hρT1 : 8 * (8 * B / r ^ 2) * P * ρT ≤ 1) (hρT2 : 8 * P * L * ρT ≤ r)
    (hρT3 : C₃ * P * L * ρT ≤ 1) (hρT4 : L * ρT ≤ ρ₁) {ρc : ℝ}
    (hconj : ∀ a : A, ‖a - 1‖ < ρc → ∀ w : Aˣ, ‖(w : A)‖ * ‖((w⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρc →
      localLog ℂ A (w * a * ((w⁻¹ : Aˣ) : A)) = w * localLog ℂ A a * ((w⁻¹ : Aˣ) : A))
    (hlog : Real.exp (2 * (2 * (Fintype.card ι + 1) * L) * (2 * P * L * ρT + r₀)) - 1 < ρc)
    (hgauge : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      (towerIndex L N K j l.site = c.1.site ∨
        towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u j c) U l =
        selfAdjoint.expUnitary (X j c l)) :
    IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρT (C₃ * L * P ^ 2) ∧
      ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρT,
        DifferentiableAt ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨α, hαdef⟩ : ∃ α : (j : Fin (K + 1)) → retainedBonds L N K Ω j → ℕ → ℝ,
      α = fun (j : Fin (K + 1)) (_ : retainedBonds L N K Ω j) (m : ℕ) ↦
        if (j : ℕ) < m then 8 * ((L : ℝ)⁻¹ ^ (m - (j : ℕ)) * (Cl * s)) else 0 :=
    ⟨_, rfl⟩
  have hα0 : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) m, 0 ≤ α j c m := by
    intro j c m
    rw [hαdef]
    dsimp only
    split_ifs <;> positivity
  have hΛ : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (i : ℕ), i ≤ K →
      ∏ l ∈ Ico i K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α j c (l + 1))) ≤
        P * (L : ℝ) ^ (K - i) := by
    intro j c i hi
    have hnn : ∀ l ∈ Ico i K, 0 ≤ 2 * (Fintype.card ι : ℝ) * (C₁' * α j c (l + 1)) :=
      fun l _ ↦ mul_nonneg (by positivity) (mul_nonneg hC (hα0 j c (l + 1)))
    have h1 := prod_add_le_pow_card_mul_exp (Ico i K) hL0 hnn
    rw [Nat.card_Ico] at h1
    have hsum : ∑ l ∈ Ico i K, α j c (l + 1) ≤ 8 * (Cl * s) := by
      rw [hαdef]
      exact sum_Ico_ite_inv_pow_le hL2 hCs0 j i K
    have hs8 : ∑ l ∈ Ico i K, 2 * (Fintype.card ι : ℝ) * (C₁' * α j c (l + 1)) ≤
        2 * Fintype.card ι * (C₁' * (8 * (Cl * s))) := by
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hC) (by positivity)
    have hexp : Real.exp ((∑ l ∈ Ico i K, 2 * (Fintype.card ι : ℝ) * (C₁' * α j c (l + 1))) /
        L) ≤ P :=
      (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hs8 hL0.le)).trans hP
    calc ∏ l ∈ Ico i K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α j c (l + 1)))
        ≤ (L : ℝ) ^ (K - i) *
            Real.exp ((∑ l ∈ Ico i K, 2 * (Fintype.card ι : ℝ) * (C₁' * α j c (l + 1))) /
              L) := h1
      _ ≤ (L : ℝ) ^ (K - i) * P := mul_le_mul_of_nonneg_left hexp (pow_nonneg hL0.le _)
      _ = P * (L : ℝ) ^ (K - i) := mul_comm _ _
  have hY : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (m : ℕ), (j : ℕ) < m → m ≤ K →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j l.site = c.1.site ∨
          towerIndex L N m j l.site = c.1.site + Pi.single c.1.dir 1) ∧
        (towerIndex L N m j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N m j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
      Unitary.toUnits (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X j c l)) m l) =
          expField (levelLogCN A L N K (fun l ↦ (X j c l : A)) m) l ∧
        star (levelLogCN A L N K (fun l ↦ (X j c l : A)) m l) =
          levelLogCN A L N K (fun l ↦ (X j c l : A)) m l ∧
        ‖levelLogCN A L N K (fun l ↦ (X j c l : A)) m l‖ ≤ r₀ := by
    intro j c m hjm hmK l _
    obtain ⟨h1, h2, h3⟩ := (hsup j c).1 m hjm.le hmK
    refine ⟨congrFun h1 l, ?_, ?_⟩
    · have h := congrFun h2 l
      rwa [fieldStar_apply] at h
    · have h := h3 l
      rw [pow_sub_mul_inv_pow_sub_eq_inv_pow hL0.ne' hjm.le hmK] at h
      exact h.trans ((mul_le_of_le_one_left hCs0
        (pow_le_one₀ (inv_nonneg.2 hL0.le) (inv_le_one_of_one_le₀ hL1))).trans hCsr)
  have hp : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (m : ℕ), (j : ℕ) < m → m ≤ K →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c.1.site ∨
        towerIndex L N m j x = c.1.site + Pi.single c.1.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1)
        (expField (levelLogCN A L N K (fun l ↦ (X j c l : A)) m)) p : Aˣ) : A) - 1‖ ≤
        α j c m := by
    intro j c m hjm hmK p _
    have hb : ∀ l, ‖levelLogCN A L N K (fun l ↦ (X j c l : A)) m l‖ ≤
        (L : ℝ)⁻¹ ^ (m - (j : ℕ)) * (Cl * s) := fun l ↦ by
      have h := ((hsup j c).1 m hjm.le hmK).2.2 l
      rwa [pow_sub_mul_inv_pow_sub_eq_inv_pow hL0.ne' hjm.le hmK] at h
    have hδ1 : (L : ℝ)⁻¹ ^ (m - (j : ℕ)) * (Cl * s) ≤ Cl * s :=
      mul_le_of_le_one_left hCs0 (pow_le_one₀ (inv_nonneg.2 hL0.le) (inv_le_one_of_one_le₀ hL1))
    have hαm : α j c m = 8 * ((L : ℝ)⁻¹ ^ (m - (j : ℕ)) * (Cl * s)) := by
      rw [hαdef]
      simp only [hjm, ↓reduceIte]
    rw [hαm]
    exact norm_plaquetteHolonomy_expField_sub_one_le_eight_mul _ (by positivity)
      (by linarith) hb p
  have h0 := fun (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
    hS.towerNewAverageUnits_toUnits_apply_of_cone hN
      (fun l ↦ selfAdjoint.expUnitary (X j c l)) hρa harg c.1
      (fun i hji hiK c' _ t ht ↦ (hsup j c).2 i hji hiK c' t ht)
  exact hS.isLayeredLinkAveraging_structureNewCoordC_at_of_localGauge_rowwise hC hL hF hN hΩ hϱ U
    u (fun j c l ↦ selfAdjoint.expUnitary (X j c l))
    (fun j c m ↦ levelLogCN A L N K (fun l ↦ (X j c l : A)) m) α (fun j c m _ _ ↦ hα0 j c m) hΛ
    hρ₁ hC₃ hρT0 hρT1 hρT2 hρT3 hρT4 hconj hlog hgauge h0 hY hp

end IsStepChartAt

variable (A) in
/-- **The assembly at the step of (0.4) at a field of the cube of every retained row, constants
before the volume, the depth, the background, the gauges and the fields** (CMP 98 Proposition 5 in
the form CMP 102b (72), extract D l.329–379, extract C l.195; the new average is the carrier's
reading: the root average CMP 109 (0.4) with the mean over its contour family, where CMP 98 has
(15) and one contour per block point; AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD
CONE OF THE ROW, TO A LINK-SMALL FIELD: here the field of the row is `exp (i X j c)`, `X j c`
Hermitian at
the scale of the cone, the print's (3.35) in lattice units, CMP 99 (1985) 389, PDF p. 396).
WEAKER THAN THE PRINT: every retained row `(j, c)` has a gauge `u j c` and a Hermitian field
`X j c` of the WHOLE torus with links at most `L^{-(K-j)} s` and curls at most `L^{-2(K-j)} s`
(the print: `|A| < O(1) M α₀ (L^{j'} η)^{-1}`, `|∇^η A| < O(1) M α₀ (L^{j'} η)^{-2}` on the cube
`□` of index `j' = K - j` only, `s = O(1) M α₀`; the extension of the field of the cube to the
torus is not given here), with `U^{u j c} = exp (i X j c)` on the fine links of the cone of `c`
(that a cube of (3.35) contains the cone is this premise); the plain curl for `∇^η`; the constants
depend on `d`, `L` and `A` (a READING of "depend on d and L only"); `N ≥ 4` with
`2 (R + 1) ≤ L N`. The level fields, the loops and `h0` of every row are supplied by
`exists_levelLogCN_levelHypothesis_of_le` from the level of the row on, and the plaquette bounds
per row `8 L^{-(m-j)} C s` by `norm_plaquetteHolonomy_expField_sub_one_le_eight_mul` (their sum
over the levels of the cone is at most `8 C s`). BINDERS: the smallness `s₀`, the radius `ρ`, the
constant `C` and the separation `ϱ₀` first; then the domain sequence, `N`, `K`, `Ω`, `U`, the
gauges `u`, the fields `X` and `s ≤ s₀`: `s₀`, `ρ`, `C`, `ϱ₀` do not depend on `N`, `K`, `Ω`, `U`,
the gauges or the fields. Conclusion: the retained rows of the composite at `U` satisfy
`IsLayeredLinkAveraging … ρ C` and are differentiable on the layered ball of radius `ρ`. -/
theorem exists_isLayeredLinkAveraging_structureNewCoordC_of_cubeField [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ s₀ > 0, ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        4 ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (u : (j : Fin (K + 1)) → retainedBonds L N K Ω j → (ι → ZMod (towerSize L N K)) →
          unitary A)
        (X : (j : Fin (K + 1)) → retainedBonds L N K Ω j →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) (s : ℝ),
      0 < s → s ≤ s₀ →
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) l,
        ‖(X j c l : A)‖ ≤ ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ * s) →
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) p,
        ‖curlC (Pi.single · 1) (fun l ↦ (X j c l : A)) p‖ ≤
          ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ ^ 2 * s) →
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        (towerIndex L N K j l.site = c.1.site ∨
          towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u j c) U l =
          selfAdjoint.expUnitary (X j c l)) →
        IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρ C ∧
          ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
            DifferentiableAt ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω)
                (ScaledSup.toFun Z)) z := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', H⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨Cl, hCl, ρa, hρa, harg, sl, hsl, HL⟩ :=
    exists_levelLogCN_levelHypothesis_of_le (ι := ι) A hL
  obtain ⟨ρc, hρc, _Cc, -, hlogc⟩ := exists_localLog_conj A
  obtain ⟨x₀, hx₀, hx₀ρ⟩ := exists_pos_lt_of_continuous
    (f := fun x ↦ Real.exp (2 * (2 * ((Fintype.card ι : ℝ) + 1) * L) * x) - 1) (by fun_prop)
    (by simp) hρc
  have hx₀ρ' : Real.exp (2 * (2 * ((Fintype.card ι : ℝ) + 1) * L) * x₀) - 1 < ρc := hx₀ρ
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hr₀' : 0 < min r₀ (x₀ / 2) := lt_min hr₀ (half_pos hx₀)
  have hCl1 : 0 < Cl + 1 := by linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ,
      s₀ = min sl (min (min r₀ (x₀ / 2) / (Cl + 1)) (1 / (4 * (Cl + 1)))) := ⟨_, rfl⟩
  have hs₀0 : 0 < s₀ := by
    rw [hs₀]
    exact lt_min hsl (lt_min (div_pos hr₀' hCl1) (by positivity))
  refine ⟨s₀, hs₀0, ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.exp (2 * Fintype.card ι * (C₁' * (8 * (Cl * s₀))) / L) :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact (Real.exp_pos _).le
  have hK₂0 : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ,
      C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 :=
    ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) hK₂0)
      (pow_nonneg hL0.le _)) (by positivity)
  obtain ⟨ρT, hρT0, hρT1, hρT2, hρT3, hρT4, hρTx⟩ :=
    exists_pos_radius_of_bundleConstants hK₂0 hP0 hL0 hC₃0 hr hρ₁ hx₀
  refine ⟨ρT, hρT0, C₃ * L * P ^ 2, mul_nonneg (mul_nonneg hC₃0 hL0.le) (sq_nonneg P),
    ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L,
    fun ϱ hϱ N K Mc _ Ω hΩ hN hN4 U u X s hs hss hXl hXc hgauge ↦ ?_⟩
  have hsl' : s ≤ sl := hss.trans (by rw [hs₀]; exact min_le_left _ _)
  have hsr : s ≤ min r₀ (x₀ / 2) / (Cl + 1) :=
    hss.trans (by rw [hs₀]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hs4 : s ≤ 1 / (4 * (Cl + 1)) :=
    hss.trans (by rw [hs₀]; exact (min_le_right _ _).trans (min_le_right _ _))
  have hCsr : Cl * s ≤ min r₀ (x₀ / 2) := by
    have h := (le_div_iff₀ hCl1).1 hsr
    nlinarith
  have hCs4 : 4 * (Cl * s) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Cl + 1))).1 hs4
    nlinarith
  have hP' : Real.exp (2 * Fintype.card ι * (C₁' * (8 * (Cl * s))) / L) ≤ P := by
    rw [hP]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hL0.le)
    have h8 : C₁' * (8 * (Cl * s)) ≤ C₁' * (8 * (Cl * s₀)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hss hCl) (by norm_num)) hC₁'
    exact mul_le_mul_of_nonneg_left h8 (by positivity)
  have hlogT : Real.exp (2 * (2 * (Fintype.card ι + 1) * L) *
      (2 * P * L * ρT + min r₀ (x₀ / 2))) - 1 < ρc := by
    have hR0 : (0 : ℝ) ≤ 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L) := by positivity
    have hle : 2 * P * L * ρT + min r₀ (x₀ / 2) ≤ x₀ := by
      have := min_le_right r₀ (x₀ / 2)
      linarith
    have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hR0)
    linarith
  have hsup := fun (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
    HL N K hN j ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ (inv_pos.2 (pow_pos hL0 _))
      (le_of_eq (mul_inv_cancel₀ (pow_ne_zero _ hL0.ne'))) (X j c) s hs hsl' (hXl j c)
      (hXc j c)
  have hS' := (H N hN hN4).mono_r₀ hr₀' (min_le_left _ _)
  exact hS'.isLayeredLinkAveraging_structureNewCoordC_at_of_cubeField
    hC₁' hL isContourChoice_contourFamily le_rfl hΩ hϱ U u X (mul_nonneg hCl hs.le) hCsr hCs4
    hρa harg hsup hP' (fun x hx ↦ hlog x (by rwa [Metric.mem_ball, dist_zero_right])) hC₃
    hρT0 hρT1 hρT2 hρT3 hρT4 (fun a ha w hw ↦ (hlogc a ha).2.2 w hw) hlogT hgauge

end LatticeGauge
