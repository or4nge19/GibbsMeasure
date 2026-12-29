/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.StressExpansionDiagonal
public import GibbsMeasure.Model.LatticeGauge.Abelian.CutoffPotential

/-!
# The coefficient of the stress density through the Abelian background, on the torus

The `𝖵₆` half of [CA] Lemma 10.4:lem-coefficient-bounds (iii) in its evaluation form. For a
colour-diagonal field `r T`, the second-order coefficient of the stress density is the explicit
expression `deriv_deriv_stressDensity_expField_smul_const` in the curvature of `r` on `p` and on the
squares `p(ℓ, ±τ)`. If that curvature is a constant curvature `f` up to `ε` there
(`abs_deriv_deriv_stressDensity_smul_const_sub_le`), the coefficient is the constant-curvature
value `2 G V_{στ}(f; p)` (`stressValue`) up to `4 G ε (2F + ε)`, `G = ∑_b g(Y_b, T)²`; at constant
curvature `V_{στ}(f; p) = F_{τμ} F_{σμ}`, `μ` the direction of `p` other than `σ`
(`StressExpansionDiagonal.lean`).

On the torus, for the Abelian background `r` of the cut-off constant curvature `f` (a minimiser of
`‖curl x‖²` under the double-contour constraint `Q_W x = Q_W A₀`, `A₀ = cutoffPotential y₀ f D`),
the curvature is `f` up to `ε = (6 d + 3) F ∑_{m < k} K e^{-β (D/2) / L^m}` within `D / 2` of `y₀`
(`exists_abs_curl_sub_le_of_isMin_cutoffPotential_of_le`); hence, at every plaquette within
`D / 2 - 2` of `y₀`, the coefficient of the stress density is `2 G V_{στ}(f; p)` up to
`4 G ε (2F + ε)` (`exists_abs_deriv_deriv_stressDensity_sub_le_of_isMin_cutoffPotential`).
-/

@[expose] public section

noncomputable section

open Complex Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {X ι n B : Type*} [AddCommGroup X] [DecidableEq X] [LinearOrder ι] [Fintype n]
  [DecidableEq n] [Fintype B] (e : ι → X)

/-- **The constant-curvature value of the stress density** at `p = {x; α, β}`:
`∑_k o_k(σ) s_k f₀ (-g_{μ_k})`, the terms with `μ_k = τ` absent, for the curvature `f₀` of `p` and
the values `g_μ` of the curvature on the squares spanned by `μ` then `τ`. -/
def stressValue (p : LatticePlaquette X ι) (σ τ : ι) (f₀ : ℝ) (g : ι → ℝ) : ℝ :=
  ∑ k : Fin 4, p.linkOffset k σ * LatticePlaquette.linkSign k * f₀ *
    (if (p.boundaryLink e k).dir = τ then 0 else -g (p.boundaryLink e k).dir)

omit [AddCommGroup X] [DecidableEq X] in
theorem LatticePlaquette.abs_linkOffset_le (p : LatticePlaquette X ι) (k : Fin 4) (σ : ι) :
    |p.linkOffset k σ| ≤ 1 / 2 := by
  classical
  fin_cases k <;>
  · simp only [LatticePlaquette.linkOffset, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> norm_num

theorem LatticePlaquette.abs_linkSign (k : Fin 4) : |LatticePlaquette.linkSign k| = 1 := by
  fin_cases k <;> simp [LatticePlaquette.linkSign]

/-- **The coefficient of the stress density near a constant curvature**: if the curvature of `r`
on `p` is `f₀` up to `ε`, and on the squares spanned by `μ_k` then `τ` at the two ends read by the
link `k` it is `g_{μ_k}` up to `ε` (`|f₀|, |g| ≤ F`), then
`|∂_t² 𝔰_{στ}(p) |₀ - 2 G V| ≤ 4 G ε (2F + ε)`, `G = ∑_b g(Y_b, T)²`. -/
theorem abs_deriv_deriv_stressDensity_smul_const_sub_le (he : ∀ i, e i ≠ 0)
    (r : LatticeLink X ι → ℝ) (T : Matrix n n ℂ) (Y : B → Matrix n n ℂ)
    (hY : ∀ b, (trace (Y b)).re = 0) (p : LatticePlaquette X ι) (σ τ : ι) {f₀ F ε : ℝ}
    {g : ι → ℝ} (hε : 0 ≤ ε) (hf₀ : |f₀| ≤ F) (hg : ∀ μ, |g μ| ≤ F)
    (h0 : |Abelian.curl e r p - f₀| ≤ ε)
    (hk : ∀ k : Fin 4, (p.boundaryLink e k).dir ≠ τ →
      |squareCurl e r (p.boundaryLink e k).site (p.boundaryLink e k).dir τ -
          g (p.boundaryLink e k).dir| ≤ ε ∧
        |squareCurl e r ((p.boundaryLink e k).site - e τ) (p.boundaryLink e k).dir τ -
          g (p.boundaryLink e k).dir| ≤ ε) :
    |deriv (deriv fun t : ℝ ↦ stressDensity e (Units.coeHom (Matrix n n ℂ)) Y p σ τ
        (expField (t • fun l ↦ (r l : ℂ) • T))) 0 -
      2 * (∑ b, colourFactor (Y b) T ^ 2) * stressValue e p σ τ f₀ g| ≤
      4 * (∑ b, colourFactor (Y b) T ^ 2) * (ε * (2 * F + ε)) := by
  rw [deriv_deriv_stressDensity_expField_smul_const e he r T Y hY, stressValue, ← mul_sub,
    ← sum_sub_distrib, abs_mul]
  set G := ∑ b, colourFactor (Y b) T ^ 2 with hG
  have hG0 : 0 ≤ G := sum_nonneg fun b _ ↦ sq_nonneg _
  have hF0 : 0 ≤ F := (abs_nonneg _).trans hf₀
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * G),
    show 4 * G * (ε * (2 * F + ε)) = 2 * G * (2 * (ε * (2 * F + ε))) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- termwise: `|o s (c₀ X - f₀ Y)| ≤ ½ (ε (F + ε) + F ε)`
  have hterm (k : Fin 4) :
      |p.linkOffset k σ * LatticePlaquette.linkSign k * Abelian.curl e r p *
          (if (p.boundaryLink e k).dir = τ then 0 else
            -(squareCurl e r (p.boundaryLink e k).site (p.boundaryLink e k).dir τ +
              squareCurl e r ((p.boundaryLink e k).site - e τ) (p.boundaryLink e k).dir τ) / 2) -
        p.linkOffset k σ * LatticePlaquette.linkSign k * f₀ *
          (if (p.boundaryLink e k).dir = τ then 0 else -g (p.boundaryLink e k).dir)| ≤
        1 / 2 * (ε * (2 * F + ε)) := by
    have ho := LatticePlaquette.abs_linkOffset_le p k σ
    have hs := LatticePlaquette.abs_linkSign k
    split_ifs with hd
    · simp only [mul_zero, sub_zero, abs_zero]
      positivity
    · obtain ⟨hplus, hminus⟩ := hk k hd
      set c₀ := Abelian.curl e r p
      set cP := squareCurl e r (p.boundaryLink e k).site (p.boundaryLink e k).dir τ
      set cM := squareCurl e r ((p.boundaryLink e k).site - e τ) (p.boundaryLink e k).dir τ
      set gμ := g (p.boundaryLink e k).dir
      have hgμ := hg (p.boundaryLink e k).dir
      have hX : |-(cP + cM) / 2 - -gμ| ≤ ε := by
        rw [show -(cP + cM) / 2 - -gμ = -((cP - gμ) + (cM - gμ)) / 2 by ring, abs_div, abs_neg,
          abs_two]
        have := abs_add_le (cP - gμ) (cM - gμ)
        linarith
      have hXabs : |-(cP + cM) / 2| ≤ F + ε := by
        have := abs_sub_abs_le_abs_sub (-(cP + cM) / 2) (-gμ)
        rw [abs_neg] at this
        linarith
      have hprod : |c₀ * (-(cP + cM) / 2) - f₀ * -gμ| ≤ ε * (2 * F + ε) := by
        rw [show c₀ * (-(cP + cM) / 2) - f₀ * -gμ =
          (c₀ - f₀) * (-(cP + cM) / 2) + f₀ * (-(cP + cM) / 2 - -gμ) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        calc |c₀ - f₀| * |-(cP + cM) / 2| + |f₀| * |-(cP + cM) / 2 - -gμ|
            ≤ ε * (F + ε) + F * ε := add_le_add (mul_le_mul h0 hXabs (abs_nonneg _) hε)
              (mul_le_mul hf₀ hX (abs_nonneg _) hF0)
          _ = ε * (2 * F + ε) := by ring
      rw [show p.linkOffset k σ * LatticePlaquette.linkSign k * c₀ * (-(cP + cM) / 2) -
          p.linkOffset k σ * LatticePlaquette.linkSign k * f₀ * -gμ =
          (p.linkOffset k σ * LatticePlaquette.linkSign k) *
            (c₀ * (-(cP + cM) / 2) - f₀ * -gμ) by ring, abs_mul, abs_mul, hs, mul_one]
      exact mul_le_mul ho hprod (abs_nonneg _) (by norm_num)
  calc |∑ k : Fin 4, _| ≤ ∑ k : Fin 4, 1 / 2 * (ε * (2 * F + ε)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ hterm k)
    _ = 2 * (ε * (2 * F + ε)) := by simp; ring

/-! ### Squares and plaquettes -/

/-- The antisymmetric extension `f̃(μ, τ)` of a curvature given on the ordered pairs. -/
def antisymmCurvature (f : ι → ι → ℝ) (μ τ : ι) : ℝ :=
  if μ < τ then f μ τ else if τ < μ then -f τ μ else 0

omit [AddCommGroup X] [DecidableEq X] in
theorem abs_antisymmCurvature_le {f : ι → ι → ℝ} {F : ℝ} (hF0 : 0 ≤ F)
    (hF : ∀ μ ν, |f μ ν| ≤ F) (μ τ : ι) : |antisymmCurvature f μ τ| ≤ F := by
  unfold antisymmCurvature
  split_ifs
  · exact hF μ τ
  · rw [abs_neg]; exact hF τ μ
  · simpa using hF0

omit [DecidableEq X] in
/-- **A square is a plaquette, up to orientation**: if the curvature of `r` on the plaquette at `x`
spanned by `μ` and `τ` is `f` up to `ε`, then the curl on the square at `x` spanned by `μ` then `τ`
is `f̃(μ, τ)` up to `ε`. -/
theorem abs_squareCurl_sub_antisymmCurvature_le (r : LatticeLink X ι → ℝ) (f : ι → ι → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (x : X) (μ τ : ι)
    (h : ∀ q : LatticePlaquette X ι, q.site = x → ((q.dir1 = μ ∧ q.dir2 = τ) ∨
      (q.dir1 = τ ∧ q.dir2 = μ)) → |Abelian.curl e r q - f q.dir1 q.dir2| ≤ ε) :
    |squareCurl e r x μ τ - antisymmCurvature f μ τ| ≤ ε := by
  rcases lt_trichotomy μ τ with hlt | rfl | hgt
  · have := h ⟨x, μ, τ, hlt⟩ rfl (Or.inl ⟨rfl, rfl⟩)
    rw [curl_eq_squareCurl] at this
    rwa [antisymmCurvature, ite_eq_left hlt]
  · simp [squareCurl, antisymmCurvature, hε]
  · have := h ⟨x, τ, μ, hgt⟩ rfl (Or.inr ⟨rfl, rfl⟩)
    rw [curl_eq_squareCurl] at this
    rw [squareCurl_swap, antisymmCurvature, ite_eq_right (not_lt.2 hgt.le), ite_eq_left hgt,
      show -squareCurl e r x τ μ - -f τ μ = -(squareCurl e r x τ μ - f τ μ) by ring, abs_neg]
    exact this

end LatticeGauge

/-! ### On the torus, through the Abelian background -/

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The curvature of the Abelian background is `f` within `D / 2` of the centre**, up to
`(6 d + 3) F ∑_{m < k} K e^{-β (D/2) / L^m}`. -/
theorem exists_abs_curl_sub_le_of_isMin_cutoffPotential_of_le (hL : Odd L) :
    ∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ (k N : ℕ) [NeZero N] (f : ι → ι → ℝ) (F : ℝ) (D : ℕ)
      (y₀ : ι → ZMod (towerSize L N k)), (∀ μ ν, |f μ ν| ≤ F) → 1 ≤ D →
      2 * (Fintype.card ι * (3 * D) + 2) ≤ towerSize L N k →
      ∀ y : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ,
        iterBlockAverage L N k y = iterBlockAverage L N k (cutoffPotential y₀ f D) →
        (∀ x, iterBlockAverage L N k x = iterBlockAverage L N k (cutoffPotential y₀ f D) →
          ∑ q, curl (Pi.single · 1) y q ^ 2 ≤ ∑ q, curl (Pi.single · 1) x q ^ 2) →
        ∀ q : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, torusDist q.site y₀ ≤ D / 2 →
          |curl (Pi.single · 1) y q - f q.dir1 q.dir2| ≤
            (6 * Fintype.card ι + 3) * F *
              ∑ m ∈ Finset.range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m)) := by
  obtain ⟨K, β, hK, hβ, h⟩ := exists_abs_curl_sub_le_of_isMin (ι := ι) hL
  refine ⟨K, β, hK, hβ, fun k N _ f F D y₀ hF hD hn y hy hmin q hq ↦ ?_⟩
  obtain ⟨hloc, hM⟩ := curl_cutoffPotential_eq_and_abs_sub_le y₀ f hF hD hn
  have hD0 : (0 : ℝ) < D / 2 := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  refine h k N (cutoffPotential y₀ f D) y hy hmin f _ (D / 2) q hD0 (fun q' hq' ↦ hloc q' ?_) hM
  have := torusDist_triangle q'.site q.site y₀
  linarith

theorem torusDist_add_single_le_add {M : ℕ} [NeZero M] (x y : ι → ZMod M) (μ : ι) :
    torusDist (x + Pi.single μ 1) y ≤ torusDist x y + 1 := by
  have h1 := torusDist_add_single_le x μ
  have h2 := torusDist_triangle (x + Pi.single μ 1) x y
  rw [torusDist_comm] at h1
  linarith

theorem torusDist_sub_single_le_add {M : ℕ} [NeZero M] (x y : ι → ZMod M) (μ : ι) :
    torusDist (x - Pi.single μ 1) y ≤ torusDist x y + 1 := by
  have h1 := torusDist_add_single_le (x - Pi.single μ 1) μ
  rw [sub_add_cancel] at h1
  have h2 := torusDist_triangle (x - Pi.single μ 1) x y
  linarith

/-- **The coefficient of the stress density through the Abelian background, on the torus**: for
odd `L` there are `K, β > 0` such that at every plaquette within `D / 2 - 2` of `y₀`, for the
Abelian background `y` of the cut-off constant curvature `f` and every colour `T`,
`|∂_t² 𝔰_{στ}(p)(exp (i t y T)) |₀ - 2 G V_{στ}(f; p)| ≤ 4 G ε (2F + ε)`,
`ε = (6 d + 3) F ∑_{m < k} K e^{-β (D/2) / L^m}`. -/
theorem exists_abs_deriv_deriv_stressDensity_sub_le_of_isMin_cutoffPotential (hL : Odd L)
    {n B : Type*} [Fintype n] [DecidableEq n] [Fintype B] :
    ∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ (k N : ℕ) [NeZero N] (f : ι → ι → ℝ) (F : ℝ) (D : ℕ)
      (y₀ : ι → ZMod (towerSize L N k)), (∀ μ ν, |f μ ν| ≤ F) → 1 ≤ D →
      2 * (Fintype.card ι * (3 * D) + 2) ≤ towerSize L N k →
      ∀ y : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ,
        iterBlockAverage L N k y = iterBlockAverage L N k (cutoffPotential y₀ f D) →
        (∀ x, iterBlockAverage L N k x = iterBlockAverage L N k (cutoffPotential y₀ f D) →
          ∑ q, curl (Pi.single · 1) y q ^ 2 ≤ ∑ q, curl (Pi.single · 1) x q ^ 2) →
        ∀ (T : Matrix n n ℂ) (Y : B → Matrix n n ℂ), (∀ b, (Matrix.trace (Y b)).re = 0) →
        ∀ (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) (σ τ : ι),
          torusDist p.site y₀ + 2 ≤ D / 2 →
          |deriv (deriv fun t : ℝ ↦ stressDensity (Pi.single · 1)
              (Units.coeHom (Matrix n n ℂ)) Y p σ τ (expField (t • fun l ↦ (y l : ℂ) • T))) 0 -
            2 * (∑ b, colourFactor (Y b) T ^ 2) * stressValue (Pi.single · 1) p σ τ
              (f p.dir1 p.dir2) (fun μ ↦ antisymmCurvature f μ τ)| ≤
          4 * (∑ b, colourFactor (Y b) T ^ 2) *
            (((6 * Fintype.card ι + 3) * F *
              ∑ m ∈ Finset.range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m))) *
              (2 * F + (6 * Fintype.card ι + 3) * F *
                ∑ m ∈ Finset.range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m)))) := by
  obtain ⟨K, β, hK, hβ, h⟩ := exists_abs_curl_sub_le_of_isMin_cutoffPotential_of_le (ι := ι) hL
  refine ⟨K, β, hK, hβ, fun k N _ f F D y₀ hF hD hn y hy hmin T Y hY p σ τ hp ↦ ?_⟩
  have hb := h k N f F D y₀ hF hD hn y hy hmin
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF p.dir1 p.dir2)
  have hε0 : 0 ≤ (6 * Fintype.card ι + 3) * F *
      ∑ m ∈ Finset.range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m)) :=
    mul_nonneg (mul_nonneg (by positivity) hF0)
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg hK (Real.exp_pos _).le)
  have h2 : 2 ≤ towerSize L N k := by omega
  have : Fact (1 < towerSize L N k) := ⟨by omega⟩
  have he : ∀ i : ι, (Pi.single i (1 : ZMod (towerSize L N k)) : ι → ZMod (towerSize L N k)) ≠ 0 :=
    fun i hi ↦ (one_ne_zero : (1 : ZMod (towerSize L N k)) ≠ 0) (by simpa using congrFun hi i)
  have hsite (j : Fin 4) :
      torusDist (p.boundaryLink (Pi.single · 1) j).site y₀ ≤ torusDist p.site y₀ + 1 := by
    fin_cases j
    · simp [LatticePlaquette.boundaryLink]
    · exact torusDist_add_single_le_add _ _ _
    · exact torusDist_add_single_le_add _ _ _
    · simp [LatticePlaquette.boundaryLink]
  refine abs_deriv_deriv_stressDensity_smul_const_sub_le _ he y T Y hY p σ τ hε0 (hF _ _)
    (abs_antisymmCurvature_le hF0 hF · τ) (hb p (by linarith)) fun j hj ↦ ⟨?_, ?_⟩
  · refine abs_squareCurl_sub_antisymmCurvature_le _ y f hε0 _ _ _ fun q hq _ ↦ hb q ?_
    rw [hq]
    linarith [hsite j]
  · refine abs_squareCurl_sub_antisymmCurvature_le _ y f hε0 _ _ _ fun q hq _ ↦ hb q ?_
    rw [hq]
    linarith [hsite j, torusDist_sub_single_le_add (p.boundaryLink (Pi.single · 1) j).site y₀ τ]

end LatticeGauge.Abelian
