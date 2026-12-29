/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.CutoffPotential

/-!
# The moment form of the coefficient equals its evaluation form on the torus

The coefficient `β^r` of [CA] Lemma 10.4 is read from the second moments of the Hessian kernel of
a family, `∑_{x,x′} D²F[h_x, h_{x′}] (x - y)_κ (x′ - y)_λ`; contracted with a constant curvature
`f ⊗ f`, for the Abelian quadratic form `A ↦ ∑_p c(p) (curl H_k Q_k A)(p)²`, this is the form
evaluated on the linear potential `a` of `f` with the coordinates of `x - y` lifted to
`(-n/2, n/2]` (`curvaturePotential`): the **moment form**. On the torus `a` is not a smooth field:
it jumps at the seam, where its curl is of order `n F`. The **evaluation form** reads the cut-off
potential `A₀ = χ a` instead (`cutoffPotential`,
`exists_abs_sum_mul_curl_sq_sub_le_of_isMin_cutoffPotential`).

**Theorem** (`exists_abs_curl_lineLandauMinimizer_curvaturePotential_sub_le`). Within `D/2` of the
centre, the curvature of the Abelian background of the uncut linear potential is `f` up to
`(2 d n + 12 d + 7) F ∑_{m < k} K e^{-β (D/2) / L^m}`, `n` the side of the torus. The proof applies
the multiscale decay of CA-9 (`exists_abs_curl_lineLandauMinimizer_iterLineAverage_sub_le`, the
per-level decay of the tower's fluctuation curvatures) twice: to `χ a`, with the cutoff bound
`|curl χ a - f| ≤ (6d + 3) F`, and to the difference `a - χ a`, whose curl vanishes within `D/2`
and is at most `2 d n F + (6d + 4) F` everywhere (the seam included). Hence
(`exists_abs_sum_mul_curl_sq_lineLandauMinimizer_curvaturePotential_sub_le`) the moment form is
`∑_p c(p) f(p)²` up to `(∑ |c|) ε′ (2F + ε′)`, `ε′` that error: the moment form and the evaluation
form agree up to an error exponentially small in `D / L^k`, times the side `n`.
-/

@[expose] public section

noncomputable section

open Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- The `ℓ¹` distance of the torus `(ℤ/n)^ι` is at most `#ι · n / 2`. -/
theorem torusDist_le_card_mul_half {n : ℕ} [NeZero n] (x y : ι → ZMod n) :
    torusDist x y ≤ Fintype.card ι * ((n : ℝ) / 2) := by
  rw [torusDist]
  calc ∑ ν, (((x ν - y ν).valMinAbs.natAbs : ℕ) : ℝ) ≤ ∑ _ν : ι, ((n : ℝ) / 2) :=
        sum_le_sum fun ν _ ↦ by
          have h := ZMod.natAbs_valMinAbs_le (x ν - y ν)
          have h' : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
          exact (Nat.cast_le.2 h).trans h'
    _ = Fintype.card ι * ((n : ℝ) / 2) := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **The curl of the uncut linear potential is at most `2 d n F`**, the seam included. -/
theorem abs_curl_curvaturePotential_le {n : ℕ} [NeZero n] (p₀ : ι → ZMod n) (f : ι → ι → ℝ)
    {F : ℝ} (hF0 : 0 ≤ F) (hF : ∀ μ ν, |f μ ν| ≤ F) (q : LatticePlaquette (ι → ZMod n) ι) :
    |curl (Pi.single · 1) (curvaturePotential p₀ f) q| ≤
      2 * Fintype.card ι * n * F := by
  have hb (l : LatticeLink (ι → ZMod n) ι) :
      |curvaturePotential p₀ f l| ≤ F * (Fintype.card ι * ((n : ℝ) / 2)) :=
    (abs_curvaturePotential_le p₀ f hF0 hF l).trans
      (mul_le_mul_of_nonneg_left (torusDist_le_card_mul_half _ _) hF0)
  rw [curl_apply]
  have h1 := hb ⟨q.site, q.dir1⟩
  have h2 := hb ⟨q.site + Pi.single q.dir1 1, q.dir2⟩
  have h3 := hb ⟨q.site + Pi.single q.dir2 1, q.dir1⟩
  have h4 := hb ⟨q.site, q.dir2⟩
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> nlinarith

variable {L : ℕ} [NeZero L]

/-- **The moment form: the curvature of the Abelian background of the uncut linear potential**.
For odd `L` there are `K, β > 0` such that, within `D / 2` of the centre `p₀`, the curvature of
`H_k Q_k a`, `a` the lifted linear potential of `f`, is `f` up to
`(2 d n + 12 d + 7) F ∑_{m < k} K e^{-β (D/2) / L^m}`. -/
theorem exists_abs_curl_lineLandauMinimizer_curvaturePotential_sub_le (hL : Odd L) :
    ∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ (k N : ℕ) [NeZero N] (f : ι → ι → ℝ) (F : ℝ) (D : ℕ)
      (p₀ : ι → ZMod (towerSize L N k)) (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι),
      (∀ μ ν, |f μ ν| ≤ F) → 1 ≤ D → 2 * (Fintype.card ι * (3 * D) + 2) ≤ towerSize L N k →
      torusDist p.site p₀ ≤ D / 2 →
      |curl (Pi.single · 1) (lineLandauMinimizer L N k
          (iterLineAverage L N k (curvaturePotential p₀ f))) p - f p.dir1 p.dir2| ≤
        (2 * Fintype.card ι * towerSize L N k + 12 * Fintype.card ι + 7) * F *
          ∑ m ∈ range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m)) := by
  obtain ⟨K, β, hK, hβ, h⟩ :=
    exists_abs_curl_lineLandauMinimizer_iterLineAverage_sub_le (ι := ι) hL
  refine ⟨K, β, hK, hβ, fun k N _ f F D p₀ p hF hD hn hp ↦ ?_⟩
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF p.dir1 p.dir2)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D / 2 := by linarith
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨p.dir1⟩
  have hnR : (2 * (Fintype.card ι * (3 * D) + 2) : ℝ) ≤ towerSize L N k := by
    exact_mod_cast hn
  have hdD : (3 * D : ℝ) ≤ Fintype.card ι * (3 * D) := by
    have := mul_le_mul_of_nonneg_right hd (by linarith : (0 : ℝ) ≤ 3 * D)
    linarith
  obtain ⟨hloc, hM⟩ := curl_cutoffPotential_eq_and_abs_sub_le p₀ f hF hD hn
  -- the cut-off potential
  have hA := h k N (cutoffPotential p₀ f D) f ((6 * Fintype.card ι + 3) * F) (D / 2) p hD0
    (fun q hq ↦ hloc q (by linarith [torusDist_triangle q.site p.site p₀])) hM
  -- the difference `a - χ a`
  have hdiff := h k N (curvaturePotential p₀ f - cutoffPotential p₀ f D) (fun _ _ ↦ 0)
    ((2 * Fintype.card ι * towerSize L N k + 6 * Fintype.card ι + 4) * F) (D / 2) p hD0
    (fun q hq ↦ by
      have hq0 : torusDist q.site p₀ < D := by linarith [torusDist_triangle q.site p.site p₀]
      rw [map_sub, Pi.sub_apply, hloc q hq0, curl_curvaturePotential p₀ f q (by
        rw [torusDist_comm]
        linarith), sub_self])
    (fun q ↦ by
      rw [map_sub, Pi.sub_apply, sub_zero]
      have h1 := abs_curl_curvaturePotential_le p₀ f hF0 hF q
      have h2 := hM q
      have h3 := abs_sub_abs_le_abs_sub (curl (Pi.single · 1) (cutoffPotential p₀ f D) q)
        (f q.dir1 q.dir2)
      have h4 := hF q.dir1 q.dir2
      have h5 := abs_sub (curl (Pi.single · 1) (curvaturePotential p₀ f) q)
        (curl (Pi.single · 1) (cutoffPotential p₀ f D) q)
      linarith)
  simp only [map_sub, Pi.sub_apply, sub_zero] at hdiff
  have htri := abs_sub_le
    (curl (Pi.single · 1) (lineLandauMinimizer L N k
      (iterLineAverage L N k (curvaturePotential p₀ f))) p)
    (curl (Pi.single · 1) (lineLandauMinimizer L N k
      (iterLineAverage L N k (cutoffPotential p₀ f D))) p) (f p.dir1 p.dir2)
  generalize ∑ m ∈ range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m)) = S at hA hdiff ⊢
  linarith

/-- **The moment form is `∑ c f²`**: for a weight `c` supported within `D / 2` of `p₀`, the
quadratic form `∑_p c(p) (curl H_k Q_k a)(p)²` of the uncut linear potential is `∑_p c(p) f(p)²` up
to `(∑ |c|) ε′ (2F + ε′)`. -/
theorem exists_abs_sum_mul_curl_sq_lineLandauMinimizer_curvaturePotential_sub_le
    (hL : Odd L) :
    ∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ (k N : ℕ) [NeZero N] (f : ι → ι → ℝ) (F : ℝ) (D : ℕ)
      (p₀ : ι → ZMod (towerSize L N k))
      (c : LatticePlaquette (ι → ZMod (towerSize L N k)) ι → ℝ),
      (∀ μ ν, |f μ ν| ≤ F) → 1 ≤ D → 2 * (Fintype.card ι * (3 * D) + 2) ≤ towerSize L N k →
      (∀ p, c p ≠ 0 → torusDist p.site p₀ ≤ D / 2) →
      |∑ p, c p * curl (Pi.single · 1) (lineLandauMinimizer L N k
          (iterLineAverage L N k (curvaturePotential p₀ f))) p ^ 2 -
        ∑ p, c p * f p.dir1 p.dir2 ^ 2| ≤
      (∑ p, |c p|) * (((2 * Fintype.card ι * towerSize L N k + 12 * Fintype.card ι + 7) * F *
          ∑ m ∈ range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m))) *
        (2 * F + (2 * Fintype.card ι * towerSize L N k + 12 * Fintype.card ι + 7) * F *
          ∑ m ∈ range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m)))) := by
  obtain ⟨K, β, hK, hβ, h⟩ :=
    exists_abs_curl_lineLandauMinimizer_curvaturePotential_sub_le (ι := ι) hL
  refine ⟨K, β, hK, hβ, fun k N _ f F D p₀ c hF hD hn hc ↦ ?_⟩
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦ ?_)
  by_cases hp : c p = 0
  · simp [hp]
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF p.dir1 p.dir2)
  have hε0 : 0 ≤ (2 * Fintype.card ι * towerSize L N k + 12 * Fintype.card ι + 7) * F *
      ∑ m ∈ range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m)) :=
    mul_nonneg (mul_nonneg (by positivity) hF0)
      (sum_nonneg fun m _ ↦ mul_nonneg hK (Real.exp_pos _).le)
  have h1 := h k N f F D p₀ p hF hD hn (hc p hp)
  have hb := hF p.dir1 p.dir2
  generalize (2 * Fintype.card ι * towerSize L N k + 12 * Fintype.card ι + 7) * F *
      ∑ m ∈ range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m)) = ε at h1 hε0 ⊢
  generalize curl (Pi.single · 1) (lineLandauMinimizer L N k
    (iterLineAverage L N k (curvaturePotential p₀ f))) p = x at h1 ⊢
  generalize f p.dir1 p.dir2 = b at h1 hb ⊢
  have hab : |x ^ 2 - b ^ 2| ≤ ε * (2 * F + ε) := by
    rw [sq_sub_sq, abs_mul, mul_comm]
    refine mul_le_mul h1 ?_ (abs_nonneg _) hε0
    calc |x + b| = |(x - b) + 2 * b| := by congr 1; ring
      _ ≤ |x - b| + |2 * b| := abs_add_le _ _
      _ ≤ ε + 2 * F := by rw [abs_mul, abs_two]; linarith
      _ = 2 * F + ε := by ring
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)

end LatticeGauge.Abelian
