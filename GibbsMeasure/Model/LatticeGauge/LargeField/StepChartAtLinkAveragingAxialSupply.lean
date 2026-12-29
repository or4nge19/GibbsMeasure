/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtLinkAveragingCubeSupply
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexBackground

/-!
# The field of the cone of every row from the plaquette bound (52), through the axial gauge

AT THE PLAQUETTE BOUND (52) ON THE PLAQUETTES OF THE TORUS: NOT the route of the print. The proof
of CMP 98 Proposition 5 (T. Bałaban, CMP 98 (1985) 17, PDF pp. 39–42, (143)–(157)) takes no gauge
on the cone of a row: it composes one-step bounds ((139), (148)) at the averaged backgrounds, whose
plaquettes are bounded by Proposition 2 ((54), PDF p. 26); the axial gauge of Sect. B ("let us
introduce locally the axial gauge with the initial point y", PDF p. 24) is a device inside ONE
averaging step, on a unit lattice. Here the same axial gauge is taken on the FINE lattice, once
per row, on the `ℓ¹` ball of radius `R = 2 d L^{K-j}` about a fine site `y` of the block of `c₋`
(`baseAxial`, `axialCutoffLog`): with the plaquettes within `ε L^{-2(K-j)}` of `1` ((52) with
`η = L^{-(K-j)}` and `α₀ = ε`; asked on the ball of radius `R₁ + 1` about `y`,
`R₁ = 3 d R + 1`), the cut-off axial logarithm `X` is a Hermitian field of the WHOLE torus with
links at most `L^{-(K-j)} s` and curls at most `L^{-2(K-j)} s`, and `U^{v_y} = exp (i X)` on the
fine links of the two blocks of `c`: the premises of
`exists_isLayeredLinkAveraging_structureNewCoordC_of_cubeField` for that row, with `ε` depending
on `d` and `s` only (no `M`). The cut-off makes the field global (its cost is the term `(2 / R) s`
of the curls), so no extension of a field of a cube is needed.

* `exists_axialCutoffLog_cubeField_of_plaquette_le` — the field of one row from (52) on a ball
  (`norm_ofFun_axialCutoffLog_le` and `unitaryField_axialCutoffLog_of_le` at the scale of the row).
* `exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball` — the rows of the
  composite at every background with (52) on a ball around each retained row.
* `exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le` — the same with (52) on every
  plaquette of the torus.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The field of the cone of a row from the plaquette bound (52), through the axial gauge on
the fine lattice** (AT THE PLAQUETTE BOUND (52) ON THE BALL OF THE ROW: not the print's route — the
print's axial gauge is one averaging step on a unit lattice, CMP 98 (1985) 17, PDF pp. 24–25, the
bound `|V₀(x, x + e_μ) - 1| < (|x₁ - y₁| + ⋯ + |x_{μ-1} - y_{μ-1}|) α₀`; here it is taken on the
fine lattice from a fine site `y` of the block of `c₋`, at the scale of the row). For `s > 0` there
is `ε > 0` (chosen after the dimension type, the algebra, `L` and `s`; in the proof a function of
`d` and `s`) such that for every volume `N ≥ 12 d² + 2 d + 4`, depth `K`, unitary background `U`,
level `j ≤ K`, link `c` of level `j` and fine site `y` of the block of `c₋`: if the plaquettes based
within `R₁ + 1` of `y` are within `ε L^{-2(K-j)}` of `1` (CMP 98 (52), PDF p. 26, with
`η = L^{-(K-j)}` the fine spacing in units of the row, `k = K - j` steps; `R = 2 d L^{K-j}`,
`R₁ = 3 d R + 1`), then the cut-off axial logarithm `X = axialCutoffLog U y R` has links at most
`L^{-(K-j)} s` and curls at most `L^{-2(K-j)} s` on the whole torus, and `U^{v_y} = exp (i X)` on
every fine link based in one of
the two blocks of `c`, `v_y = baseFrame U y` the axial frames. No new estimate: this is
`norm_ofFun_axialCutoffLog_le` and `unitaryField_axialCutoffLog_of_le` (whose link bound is
`norm_baseAxial_sub_one_le_of_le`) at the spacing `L^{-(K-j)}` and the radius `2 d L^{K-j}`, with
the two blocks of `c` inside that radius (`torusDist_le_of_towerIndex_eq_or`). WEAKER THAN THE
PRINT: the volume condition (the ball must not wrap around the torus; ours); the constants are
ours. -/
theorem exists_axialCutoffLog_cubeField_of_plaquette_le (L : ℕ) [NeZero L] {s : ℝ} (hs : 0 < s) :
    ∃ ε > 0, ∀ (N K : ℕ) [NeZero N], 12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ), j ≤ K →
    ∀ (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (y : ι → ZMod (towerSize L N K)),
      towerIndex L N K j y = c.site →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site y ≤
          ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - j))) + 1 : ℕ) : ℝ) + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε * ((L : ℝ) ^ (K - j))⁻¹ ^ 2) →
      (∀ l, ‖axialCutoffLog U y (2 * Fintype.card ι * L ^ (K - j)) l‖ ≤
        ((L : ℝ) ^ (K - j))⁻¹ * s) ∧
      (∀ p, ‖curlC (Pi.single · 1) (axialCutoffLog U y (2 * Fintype.card ι * L ^ (K - j))) p‖ ≤
        ((L : ℝ) ^ (K - j))⁻¹ ^ 2 * s) ∧
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c.site ∨
          towerIndex L N K j l.site = c.site + Pi.single c.dir 1) →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (baseFrame U y) U l =
          unitaryField (axialCutoffLog U y (2 * Fintype.card ι * L ^ (K - j)))
            (fieldStar_axialCutoffLog U y _) l := by
  have hpi : 0 < π := Real.pi_pos
  set Λ : ℝ := 6 * (Fintype.card ι : ℝ) ^ 2 + 1 with hΛ
  set C₀ : ℝ := π / 2 * Λ + 1 + π * (3 * (Fintype.card ι : ℝ) + 1) + 3 * π ^ 2 * Λ ^ 2
    with hC₀
  have hΛ0 : 0 < Λ := by positivity
  have hC₀0 : 0 ≤ C₀ := by positivity
  set ε : ℝ := min (min 1 (1 / (2 * π * Λ + 1))) (s / (C₀ + 1)) with hε
  have hε0 : 0 < ε :=
    lt_min (lt_min one_pos (by positivity)) (div_pos hs (by linarith))
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεa : 2 * π * Λ * ε ≤ 1 := by
    have h : ε ≤ 1 / (2 * π * Λ + 1) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    have e : ε * (2 * π * Λ + 1) = 2 * π * Λ * ε + ε := by ring
    linarith only [h, e, hε0]
  have hεs : ε * (C₀ + 1) ≤ s := by
    have h : ε ≤ s / (C₀ + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by linarith)] at h
  have hΛε : Λ * ε ≤ 1 := by
    have h3 : 3 * (Λ * ε) ≤ π * (Λ * ε) :=
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
    nlinarith only [h3, hεa, hΛ0, hε0]
  refine ⟨ε, hε0, fun N K _ hN U j hj c y hy hU ↦ ?_⟩
  have hd1 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨c.dir⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hP1 : (1 : ℝ) ≤ (L : ℝ) ^ (K - j) := one_le_pow₀ hL1
  have hP0 : (0 : ℝ) < (L : ℝ) ^ (K - j) := by linarith
  have hη : (0 : ℝ) < ((L : ℝ) ^ (K - j))⁻¹ := inv_pos.2 hP0
  have hη1 : ((L : ℝ) ^ (K - j))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP1
  have hR : 1 ≤ 2 * Fintype.card ι * L ^ (K - j) :=
    Nat.mul_pos (Nat.mul_pos two_pos hd1) (pow_pos (NeZero.pos L) _)
  have hPn : 1 ≤ L ^ (K - j) := Nat.one_le_pow _ _ (NeZero.pos L)
  have hMP : L ^ (K - j) * N ≤ towerSize L N K := by
    rw [towerSize_eq]
    exact Nat.mul_le_mul_right N (Nat.pow_le_pow_right (NeZero.pos L) (Nat.sub_le K j))
  have hM : 2 * ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - j))) + 1 : ℕ) + 1) ≤
      towerSize L N K :=
    (axialTorus_le (d := Fintype.card ι) (c := 0) hPn hMP ((Nat.add_zero _).trans_le hN)).1
  have hΛR : ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - j))) + 1 : ℕ) : ℝ) *
      ((L : ℝ) ^ (K - j))⁻¹ ≤ Λ := by
    have e : ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - j))) + 1 : ℕ) : ℝ) *
        ((L : ℝ) ^ (K - j))⁻¹ = 6 * (Fintype.card ι : ℝ) ^ 2 + ((L : ℝ) ^ (K - j))⁻¹ := by
      push_cast
      field_simp
      ring
    rw [e, hΛ]
    linarith only [hη1]
  have hball := norm_ofFun_axialCutoffLog_le hη hη1 hε0.le y hR hM hΛR hεa hU
  have hrs : ε * (π / 2 * Λ + 1 + π * (3 * Fintype.card ι + 1) + 3 * π ^ 2 * Λ ^ 2 * ε) ≤ s := by
    have h3 : 3 * π ^ 2 * Λ ^ 2 * ε ≤ 3 * π ^ 2 * Λ ^ 2 :=
      mul_le_of_le_one_right (by positivity) hε1
    have h4 : ε * (π / 2 * Λ + 1 + π * (3 * Fintype.card ι + 1) + 3 * π ^ 2 * Λ ^ 2 * ε) ≤
        ε * (C₀ + 1) :=
      mul_le_mul_of_nonneg_left (by rw [hC₀]; linarith only [h3]) hε0.le
    linarith only [h4, hεs]
  obtain ⟨hl, hc⟩ := (CurlNorm.norm_le_iff hs.le).1 (hball.trans hrs)
  refine ⟨fun l ↦ (hl l).trans_eq (mul_comm _ _), fun p ↦ (hc p).trans_eq (mul_comm _ _),
    fun l hl' ↦ ?_⟩
  have hdist : torusDist l.site y ≤ ((2 * Fintype.card ι * L ^ (K - j) : ℕ) : ℝ) := by
    have h := torusDist_le_of_towerIndex_eq_or hj c hy hl'
    have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd1
    refine h.trans ?_
    push_cast
    nlinarith only [hd, hP1]
  have hRR₁ : 2 * Fintype.card ι * L ^ (K - j) ≤
      Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - j))) + 1 :=
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hd1 three_pos)).trans_eq
      (Nat.mul_assoc _ _ _)).trans (Nat.le_succ _)
  have hl₁ : torusDist l.site y ≤
      ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - j))) + 1 : ℕ) : ℝ) :=
    hdist.trans (by exact_mod_cast hRR₁)
  have hδ : 0 ≤ ε * ((L : ℝ) ^ (K - j))⁻¹ ^ 2 := mul_nonneg hε0.le (sq_nonneg _)
  have hu1 := (norm_argSelfAdjoint_baseAxial_le hδ y hM (fun p hp' ↦ hU p hp') hl₁).1
  have hu2 : ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - j))) + 1 : ℕ) : ℝ) *
      (ε * ((L : ℝ) ^ (K - j))⁻¹ ^ 2) < 2 := by
    have e1 : ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - j))) + 1 : ℕ) : ℝ) *
        (ε * ((L : ℝ) ^ (K - j))⁻¹ ^ 2) =
          (((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - j))) + 1 : ℕ) : ℝ) *
            ((L : ℝ) ^ (K - j))⁻¹) * (ε * ((L : ℝ) ^ (K - j))⁻¹) := by ring
    have h3 : ε * ((L : ℝ) ^ (K - j))⁻¹ ≤ ε := mul_le_of_le_one_right hε0.le hη1
    have h4 := mul_le_mul hΛR h3 (mul_nonneg hε0.le hη.le) hΛ0.le
    rw [e1]
    linarith only [h4, hΛε]
  exact (unitaryField_axialCutoffLog_of_le U y hR hdist (hu1.trans_lt hu2)).symm

variable (A) in
/-- **The rows of the composite at every background with the plaquette bound (52) on a ball
around each retained row** (AT THE PLAQUETTE BOUND (52) ON A BALL AROUND EACH RETAINED ROW: NOT CMP
98 Proposition 5 and not its route — the print's proof, PDF pp. 39–42, takes no gauge on the cone;
here one axial gauge per row on the fine lattice, `exists_axialCutoffLog_cubeField_of_plaquette_le`,
supplies the premises of `exists_isLayeredLinkAveraging_structureNewCoordC_of_cubeField`). The
printed statement is CMP 98 Proposition 5 (PDF p. 42), the bound (157) of `δ/δA_b C_k(U₀, A, c)` by
`C₃ |A|` at a background with (52) (PDF p. 26), in the form of CMP 102b (72) (PDF p. 289). Here (52)
is asked in local form: for every retained row `(j, c)` some fine site `y` of the block of `c₋` has
its plaquettes within `R₁ + 1` (`R₁ = 3 d R + 1`, `R = 2 d L^{K-j}`) within `ε L^{-2(K-j)}` of `1`
(`η = L^{-(K-j)}`, the fine spacing in units of the row). WEAKER THAN THAT STATEMENT, said first:
(i) the field `z` is measured in the layered curl norm of the whole torus, where (157) has `|A|`
and (72) has `2 ε₃` of (51); (ii) the constants depend on `d`, `L` and the algebra (the print: `d`
and `L`); (iii) the bound (156) of the whole derivative and the bound (147) of the linear part are
not stated; (iv) the conclusion is the class `IsLayeredLinkAveraging`, the input of (72) in kernel
form, not (68)–(71), (73); (v) the new average is the carrier's reading, the root average CMP 109
(0.4) with the mean over its contour family, where CMP 98 has (15) and one contour per block point;
(vi) the ball of radius `R₁ + 1` is larger than the region of the local sentence of Proposition 2
(PDF p. 26), and the volume `N ≥ 12 d² + 2 d + 4` is asked besides `N ≥ 4`; (vii) the rows are
the retained rows of a domain sequence with separation `ϱ ≥ ϱ₀` and `2 (R + 1) ≤ L N`, the setting
in which (72) is used, which CMP 98 Proposition 5 does not have. BINDERS: `ε`, `ρ`, `C` and `ϱ₀`
after the dimension type, the algebra and `L` only; then the separation, `N`, `K`, `Ω` and the
background. -/
theorem exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ε > 0, ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        4 ≤ N → 12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j), ∃ y : ι → ZMod (towerSize L N K),
          towerIndex L N K j y = c.1.site ∧
          ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            torusDist p.site y ≤
              ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - (j : ℕ)))) + 1 : ℕ) : ℝ) +
                1 →
            ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
              ε * ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ ^ 2) →
        IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρ C ∧
          ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
            DifferentiableAt ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω)
                (ScaledSup.toFun Z)) z := by
  obtain ⟨s₀, hs₀, ρ, hρ, C, hC, ϱ₀, H⟩ :=
    exists_isLayeredLinkAveraging_structureNewCoordC_of_cubeField (ι := ι) A hL
  obtain ⟨ε, hε, Hs⟩ := exists_axialCutoffLog_cubeField_of_plaquette_le (ι := ι) A L hs₀
  refine ⟨ε, hε, ρ, hρ, C, hC, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN hN4 hN₀ U hU ↦ ?_⟩
  choose y hyc hyp using hU
  have key : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
      (∀ l, ‖axialCutoffLog U (y j c) (2 * Fintype.card ι * L ^ (K - (j : ℕ))) l‖ ≤
        ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ * s₀) ∧
      (∀ p, ‖curlC (Pi.single · 1)
          (axialCutoffLog U (y j c) (2 * Fintype.card ι * L ^ (K - (j : ℕ)))) p‖ ≤
        ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ ^ 2 * s₀) ∧
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c.1.site ∨
          towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (baseFrame U (y j c))
            U l =
          unitaryField (axialCutoffLog U (y j c) (2 * Fintype.card ι * L ^ (K - (j : ℕ))))
            (fieldStar_axialCutoffLog U (y j c) _) l :=
    fun j c ↦ Hs N K hN₀ U j (Nat.le_of_lt_succ j.2) c.1 (y j c) (hyc j c) (hyp j c)
  exact H ϱ hϱ N K Mc Ω hΩ hN hN4 U (fun j c ↦ baseFrame U (y j c))
    (fun j c l ↦ ⟨axialCutoffLog U (y j c) (2 * Fintype.card ι * L ^ (K - (j : ℕ))) l,
      congrFun (fieldStar_axialCutoffLog U (y j c) _) l⟩) s₀ hs₀ le_rfl
    (fun j c l ↦ (key j c).1 l) (fun j c p ↦ (key j c).2.1 p)
    (fun j c l h1 _ ↦ (key j c).2.2 l h1)

variable (A) in
/-- **The rows of the composite at every background with the plaquette bound (52) on the
torus** (AT THE PLAQUETTE BOUND (52) ON THE PLAQUETTES OF THE TORUS, `η = L^{-K}`: NOT CMP 98
Proposition 5 and not its route; the case of
`exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball` where every plaquette of the
torus is within `ε L^{-2K}` of `1`, CMP 98 (52), PDF p. 26, with the depth `k = K`). WEAKER THAN
CMP 98 Proposition 5, said first: points (i)–(v) and (vii) of
`exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball`; (52) on every plaquette of
the torus (the print: "on some set of plaquettes"); `N ≥ 12 d² + 2 d + 4` besides `N ≥ 4`.
BINDERS: `ε`, `ρ`, `C` and `ϱ₀` after the dimension type, the algebra and `L` only. -/
theorem exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ε > 0, ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        4 ≤ N → 12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε * ((L : ℝ) ^ K)⁻¹ ^ 2) →
        IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρ C ∧
          ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
            DifferentiableAt ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω)
                (ScaledSup.toFun Z)) z := by
  obtain ⟨ε, hε, ρ, hρ, C, hC, ϱ₀, H⟩ :=
    exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball (ι := ι) A hL
  refine ⟨ε, hε, ρ, hρ, C, hC, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN hN4 hN₀ U hU ↦
    H ϱ hϱ N K Mc Ω hΩ hN hN4 hN₀ U fun j c ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_towerIndex_eq (L := L) (N := N) (Nat.le_of_lt_succ j.2) c.1.site
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hP0 : (0 : ℝ) < (L : ℝ) ^ (K - (j : ℕ)) := pow_pos (by linarith) _
  have hKj : ((L : ℝ) ^ K)⁻¹ ^ 2 ≤ ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) K))
      (inv_anti₀ hP0 (pow_le_pow_right₀ hL1 (Nat.sub_le K j))) 2
  exact ⟨y, hy, fun p _ ↦ (hU p).trans (mul_le_mul_of_nonneg_left hKj hε.le)⟩

end LatticeGauge
