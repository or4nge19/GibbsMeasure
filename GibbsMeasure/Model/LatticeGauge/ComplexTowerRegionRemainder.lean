/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRegion
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRemainder

/-!
# CMP 98 Proposition 4 on a region of the tower, at every level (AVG-X (b), part 2)

The curl-aware estimates of `exists_iterCoarseLogC_curlBall` with hypotheses on a region only,
for the averages of every level `m`. The fine fields are bounded on the links based in the region
`Rg k` or one step above it (the links of the plaquettes based in `Rg k`) and their curls on the
plaquettes based in `Rg k`; the conclusions are on the links of level `m` based in `Rg m` and on
the plaquettes of level `m` whose links are based in `Rg m`. The map is the cut average
`regionLevelLogC`, equal to `levelLogC` on the links of level `m` based in `Rg m`
(`regionLevelLogC_apply_of_mem`).

* `exists_regionLevelLogC_curlBall_bound`: on the local ball the cut average of level `m` is
  analytic, with links at most `σ M` and curls at most `σ² M` on `Rg m`, `σ = L^{k-m} η`.
* `exists_regionLevelLogC_curlBall` (**Proposition 4 on a region**): at a background `Z₀` and a
  field `W` of the local balls of radii `r`, `s ≤ r`, the linear part of the cut average of level
  `m` is at most `C s σ` and its quadratic remainder at most `C s² σ` on `Rg m` (curls with `σ²`),
  the Cauchy estimates along the complex line through `Z₀` in the direction of `W`,
  componentwise.

The coarsest level `m = 0` gives the statements for the cut tower `regionIterCoarseLogC`
(`exists_regionIterCoarseLogC_curlBall_bound`, `exists_regionIterCoarseLogC_curlBall`).
-/

@[expose] public section

open Complex Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-! ### The bound on the local ball -/

section Ball

omit [Fintype ι] in
/-- A field cut to the links of a set agrees with it on the links of a plaquette in the set. -/
theorem curlC_indicator_of_mem {M : ℕ} {S : Set (LatticeLink (ι → ZMod M) ι)}
    (Y : LatticeLink (ι → ZMod M) ι → A) (p : LatticePlaquette (ι → ZMod M) ι)
    (hS : ∀ l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p), l ∈ S) :
    curlC (Pi.single · 1) (S.indicator Y) p = curlC (Pi.single · 1) Y p ∧
      plaquetteHolonomy (Pi.single · 1) (expField (S.indicator Y)) p =
        plaquetteHolonomy (Pi.single · 1) (expField Y) p := by
  have h (l : LatticeLink (ι → ZMod M) ι) (hl : l ∈ pathLinks (Pi.single · 1) p.site
      (plaquetteWord p)) : S.indicator Y l = Y l := Set.indicator_of_mem (hS l hl) Y
  obtain ⟨x, μ, ν, hμν⟩ := p
  have h₁ := h ⟨x, μ⟩ (by simp [plaquetteWord, pathLinks_cons, stepLink, stepTarget])
  have h₂ := h ⟨x + Pi.single μ 1, ν⟩ (by
    simp [plaquetteWord, pathLinks_cons, stepLink, stepTarget])
  have h₃ := h ⟨x + Pi.single ν 1, μ⟩ (by
    simp only [plaquetteWord, pathLinks_cons, pathLinks_nil, List.mem_cons, List.mem_nil_iff,
      or_false, stepLink, stepTarget, ↓reduceIte, Bool.false_eq_true]
    right; right; left
    congr 1
    abel)
  have h₄ := h ⟨x, ν⟩ (by
    simp only [plaquetteWord, pathLinks_cons, pathLinks_nil, List.mem_cons, List.mem_nil_iff,
      or_false, stepLink, stepTarget, ↓reduceIte, Bool.false_eq_true]
    right; right; right
    congr 1
    abel)
  refine ⟨by simp only [curlC_eq_sub, h₁, h₂, h₃, h₄], ?_⟩
  refine plaquetteHolonomy_congr _ x hμν ?_ ?_ ?_ ?_ <;> simp only [expField, h₁, h₂, h₃, h₄]

variable (A L) in
/-- **The cut average of level `m` on the local curl-aware ball**: there are `r > 0` and `M`,
depending on `d`, `L ≥ 2` and `A` only, such that for `L^{k-m} η ≤ 1` and a field whose links
based in `Rg k` or one step above it are at most `η r` and whose curls based in `Rg k` are at most
`η² r`, the cut average of level `m` is analytic at the field, its links based in `Rg m` are at
most `σ M` and its curls on the plaquettes whose links are based in `Rg m` at most `σ² M`,
`σ = L^{k-m} η`. -/
theorem exists_regionLevelLogC_curlBall_bound (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (N : ℕ) [NeZero N] (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → ∀ (k : ℕ) (m : Fin (k + 1)),
      (Rg m).Nonempty →
      (∀ j, (m : ℕ) ≤ j → j < k → ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ η : ℝ, 0 < η → (L : ℝ) ^ (k - m : ℕ) * η ≤ 1 →
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N k)) ι → A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
        (l.site ∈ Rg k ∨ ∃ ν, l.site - Pi.single ν 1 ∈ Rg k) → ‖Y l‖ ≤ η * r) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * r) →
      AnalyticAt ℂ (fun Y' ↦ regionLevelLogC A L N Rg k Y' m) Y ∧
      (∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι, c.site ∈ Rg m →
        ‖regionLevelLogC A L N Rg k Y m c‖ ≤ (L : ℝ) ^ (k - m : ℕ) * η * M) ∧
      ∀ P : LatticePlaquette (ι → ZMod (towerSize L N m)) ι, P.site ∈ Rg m →
        (∀ ν, P.site + Pi.single ν 1 ∈ Rg m) →
        ‖curlC (Pi.single · 1) (regionLevelLogC A L N Rg k Y m) P‖ ≤
          ((L : ℝ) ^ (k - m : ℕ) * η) ^ 2 * M := by
  obtain ⟨a₀, ha₀, ha₀4, b₀, hb₀, κa, hκa, hκa2, κb, hκb, hT⟩ :=
    exists_regionLevelLogC_le (ι := ι) A L
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (a₀ / 2) (min (1 / 16) (b₀ * Real.exp (-κb) / 2)) :=
    ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hra : r ≤ a₀ / 2 := hr ▸ min_le_left _ _
  have hr16 : r ≤ 1 / 16 := hr ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hrb : r ≤ b₀ * Real.exp (-κb) / 2 := hr ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr0, max a₀ (b₀ + 12 * a₀ ^ 2), le_max_of_le_left ha₀.le,
    fun N _ Rg hN k m hR0 hRg η hη hσ1 Y hYl hYc ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLk : (1 : ℝ) ≤ (L : ℝ) ^ (k - m : ℕ) := one_le_pow₀ hL1
  have hη1 : η ≤ 1 := by nlinarith
  set σ := (L : ℝ) ^ (k - m : ℕ) * η with hσ
  have hσ0 : 0 < σ := by positivity
  -- the field cut to the links of the plaquettes of the region
  set S : Set (LatticeLink (ι → ZMod (towerSize L N k)) ι) :=
    {l | l.site ∈ Rg k ∨ ∃ ν, l.site - Pi.single ν 1 ∈ Rg k} with hS
  have hY'l (l : LatticeLink (ι → ZMod (towerSize L N k)) ι) : ‖S.indicator Y l‖ ≤ η * r := by
    by_cases hl : l ∈ S
    · rw [Set.indicator_of_mem hl]
      exact hYl l hl
    · rw [Set.indicator_of_notMem hl, norm_zero]
      positivity
  have hpS (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) (hp : p.site ∈ Rg k) :
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p), l ∈ S := fun l hl ↦ by
    rcases site_mem_of_mem_pathLinks_plaquetteWord hl with h | ⟨ν, h⟩
    · exact Or.inl (h ▸ hp)
    · exact Or.inr ⟨ν, h ▸ hp⟩
  have hp (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) (hpR : p.site ∈ Rg k) :
      ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤
        η ^ 2 * (r + 16 * r ^ 2) := by
    obtain ⟨hc, hh⟩ := curlC_indicator_of_mem Y p (hpS p hpR)
    rw [← hh]
    refine norm_plaquetteHolonomy_expField_sub_one_le_of_curlC _ (S.indicator Y) hη.le hη1
      (by linarith) hY'l p ?_
    rw [hc]
    exact hYc p hpR
  have hS0 := towerSpacingSum_nonneg L (k - m) hη.le
  have hSl : towerSpacingSum L (k - m) η ≤ 1 := by
    refine (towerSpacingSum_le hL (k - m) hη.le).trans ?_
    rw [div_le_one (by linarith)]
    linarith
  have ha : r + κa * towerSpacingSum L (k - m) η ≤ a₀ := by
    have := mul_le_of_le_one_right hκa hSl
    linarith
  have hb : (r + 16 * r ^ 2) * Real.exp (κb * towerSpacingSum L (k - m) η) ≤ b₀ := by
    have h1 : r + 16 * r ^ 2 ≤ 2 * r := by nlinarith
    have h2 : Real.exp (κb * towerSpacingSum L (k - m) η) ≤ Real.exp κb :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right hκb hSl)
    have h3 : 2 * r * Real.exp κb ≤ b₀ := by
      have := mul_le_mul_of_nonneg_right hrb (Real.exp_pos κb).le
      rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        mul_one] at this
      linarith
    calc (r + 16 * r ^ 2) * Real.exp (κb * towerSpacingSum L (k - m) η) ≤ 2 * r * Real.exp κb :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ ≤ b₀ := h3
  obtain ⟨han, hc, hP⟩ := hT N Rg hN k m hR0 hRg Y η r (r + 16 * r ^ 2) hη.le hσ1 hr0.le
    (by positivity) ha hb (fun l hl ↦ hYl l (Or.inl hl)) hp
  -- the coarse links and curls
  have hcl (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) (hc' : c.site ∈ Rg m) :
      ‖regionLevelLogC A L N Rg k Y m c‖ ≤ σ * a₀ :=
    (hc c hc').trans (mul_le_mul_of_nonneg_left ha hσ0.le)
  refine ⟨han, fun c hc' ↦ (hcl c hc').trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hσ0.le), fun P hP0 hPν ↦ ?_⟩
  have h4 : 4 * (σ * a₀) ≤ 1 := by nlinarith
  have hcurl := norm_curlC_le_of_expField (Pi.single · 1) (regionLevelLogC A L N Rg k Y m) P
    (fun l hl ↦ hcl l (by
      rcases site_mem_of_mem_pathLinks_plaquetteWord hl with h | ⟨ν, h⟩
      · exact h ▸ hP0
      · have e : l.site = P.site + Pi.single ν 1 := by rw [h, sub_add_cancel]
        exact e ▸ hPν ν)) h4
  have hPb : ‖((plaquetteHolonomy (Pi.single · 1)
      (expField (regionLevelLogC A L N Rg k Y m)) P : Aˣ) : A) - 1‖ ≤ σ ^ 2 * b₀ :=
    (hP P hP0).trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  calc ‖curlC (Pi.single · 1) (regionLevelLogC A L N Rg k Y m) P‖
      ≤ σ ^ 2 * (b₀ + 12 * a₀ ^ 2) := by nlinarith
    _ ≤ σ ^ 2 * max a₀ (b₀ + 12 * a₀ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)


variable (A L) in
/-- **The cut tower on the local curl-aware ball** (`exists_regionLevelLogC_curlBall_bound` at the
coarsest level): there are `r > 0` and `M`, depending on `d`, `L ≥ 2` and `A` only, such that for
`L^k η ≤ 1` and a field whose links based in `Rg k` or one step above it are at most `η r` and whose
curls based in `Rg k` are at most `η² r`, the cut tower is analytic at the field, its coarse links
based in `Rg 0` are at most `σ M` and its coarse curls on the plaquettes whose links are based in
`Rg 0` at most `σ² M`, `σ = L^k η`. -/
theorem exists_regionIterCoarseLogC_curlBall_bound (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (N : ℕ) [NeZero N] (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (Rg 0).Nonempty → ∀ k : ℕ,
      (∀ j < k, ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ η : ℝ, 0 < η → (L : ℝ) ^ k * η ≤ 1 →
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N k)) ι → A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
        (l.site ∈ Rg k ∨ ∃ ν, l.site - Pi.single ν 1 ∈ Rg k) → ‖Y l‖ ≤ η * r) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * r) →
      AnalyticAt ℂ (regionIterCoarseLogC A L N Rg k) Y ∧
      (∀ c : LatticeLink (ι → ZMod N) ι, c.site ∈ Rg 0 →
        ‖regionIterCoarseLogC A L N Rg k Y c‖ ≤ (L : ℝ) ^ k * η * M) ∧
      ∀ P : LatticePlaquette (ι → ZMod N) ι, P.site ∈ Rg 0 →
        (∀ ν, P.site + Pi.single ν 1 ∈ Rg 0) →
        ‖curlC (Pi.single · 1) (regionIterCoarseLogC A L N Rg k Y) P‖ ≤
          ((L : ℝ) ^ k * η) ^ 2 * M := by
  obtain ⟨r, hr, M, hM, hB⟩ := exists_regionLevelLogC_curlBall_bound (ι := ι) A L hL
  refine ⟨r, hr, M, hM, fun N _ Rg hN hR0 k hRg η hη hσ1 Y hYl hYc ↦ ?_⟩
  have e : k - ((0 : Fin (k + 1)) : ℕ) = k := by simp
  have h := hB N Rg hN k 0 hR0 (fun j _ hj ↦ hRg j hj) η hη (by rw [e]; exact hσ1) Y hYl hYc
  rw [e] at h
  exact h

end Ball

/-! ### Proposition 4 on a region -/

section Remainder

variable (A L) in
/-- **CMP 98 Proposition 4 on a region of the tower, at every level, uniformly in the depth and
the volume**: there are `r > 0` and `C`, depending on `d`, `L ≥ 2` and `A` only, such that for
`L^{k-m} η ≤ 1`, a background `Z₀` and a field `W` bounded on the region at the radii `r` and
`s ≤ r` (links based in `Rg k` or one step above it at most `η r`, `η s`, curls based in `Rg k` at
most `η² r`, `η² s`), the cut average of level `m` is analytic at `Z₀`, and on the links based in
`Rg m` and the plaquettes whose links are based in `Rg m` its linear part at `Z₀` is at most
`C s σ` (curls `C s σ²`) and its quadratic remainder at most `C s² σ` (curls `C s² σ²`),
`σ = L^{k-m} η`. -/
theorem exists_regionLevelLogC_curlBall (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N] (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → ∀ (k : ℕ) (m : Fin (k + 1)),
      (Rg m).Nonempty →
      (∀ j, (m : ℕ) ≤ j → j < k → ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ η : ℝ, 0 < η → (L : ℝ) ^ (k - m : ℕ) * η ≤ 1 →
      ∀ (Z₀ W : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (s : ℝ), 0 < s → s ≤ r →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
        (l.site ∈ Rg k ∨ ∃ ν, l.site - Pi.single ν 1 ∈ Rg k) → ‖Z₀ l‖ ≤ η * r) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖curlC (Pi.single · 1) Z₀ p‖ ≤ η ^ 2 * r) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
        (l.site ∈ Rg k ∨ ∃ ν, l.site - Pi.single ν 1 ∈ Rg k) → ‖W l‖ ≤ η * s) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * s) →
      AnalyticAt ℂ (fun Y ↦ regionLevelLogC A L N Rg k Y m) Z₀ ∧
      (∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι, c.site ∈ Rg m →
        ‖fderiv ℂ (fun Y ↦ regionLevelLogC A L N Rg k Y m) Z₀ W c‖ ≤
          C * s * ((L : ℝ) ^ (k - m : ℕ) * η) ∧
        ‖(regionLevelLogC A L N Rg k (Z₀ + W) m - regionLevelLogC A L N Rg k Z₀ m -
          fderiv ℂ (fun Y ↦ regionLevelLogC A L N Rg k Y m) Z₀ W) c‖ ≤
            C * s ^ 2 * ((L : ℝ) ^ (k - m : ℕ) * η)) ∧
      ∀ P : LatticePlaquette (ι → ZMod (towerSize L N m)) ι, P.site ∈ Rg m →
        (∀ ν, P.site + Pi.single ν 1 ∈ Rg m) →
        ‖curlC (Pi.single · 1) (fderiv ℂ (fun Y ↦ regionLevelLogC A L N Rg k Y m) Z₀ W) P‖ ≤
            C * s * ((L : ℝ) ^ (k - m : ℕ) * η) ^ 2 ∧
        ‖curlC (Pi.single · 1) (regionLevelLogC A L N Rg k (Z₀ + W) m -
          regionLevelLogC A L N Rg k Z₀ m -
            fderiv ℂ (fun Y ↦ regionLevelLogC A L N Rg k Y m) Z₀ W) P‖ ≤
            C * s ^ 2 * ((L : ℝ) ^ (k - m : ℕ) * η) ^ 2 := by
  obtain ⟨rb, hrb, M, hM, hB⟩ := exists_regionLevelLogC_curlBall_bound (ι := ι) A L hL
  set R : ℝ := 4 * (rb / 5) with hR
  have hR0 : 0 < R := by positivity
  refine ⟨rb / 5, by positivity, max (2 * M / R) (8 * M / R ^ 2),
    le_max_of_le_left (div_nonneg (mul_nonneg zero_le_two hM) hR0.le),
    fun N _ Rg hN k m hR0' hRg η hη hσ1 Z₀ W s hs0 hsr hZl hZc hWl hWc ↦ ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) →
      LatticeLink (ι → ZMod (towerSize L N m)) ι → A,
      F = fun Y ↦ regionLevelLogC A L N Rg k Y m := ⟨_, rfl⟩
  have hFY (Y : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
      regionLevelLogC A L N Rg k Y m = F Y := by rw [hF]
  simp only [hFY]
  set σ := (L : ℝ) ^ (k - m : ℕ) * η with hσ
  have hσ0 : 0 < σ := mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) (k - m)) hη
  -- the line through `Z₀` in the direction of `W`
  set u := ((s : ℂ)⁻¹) • W with hu
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hul (l : LatticeLink (ι → ZMod (towerSize L N k)) ι)
      (hl : l.site ∈ Rg k ∨ ∃ ν, l.site - Pi.single ν 1 ∈ Rg k) : ‖u l‖ ≤ η := by
    rw [hu, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs0]
    rw [inv_mul_le_iff₀ hs0]
    linarith [hWl l hl]
  have hcurl_smul (a : ℂ) (Y : LatticeLink (ι → ZMod (towerSize L N k)) ι → A)
      (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) :
      curlC (Pi.single · 1) (a • Y) p = a • curlC (Pi.single · 1) Y p := by
    rw [← curlLinear_apply, map_smul, Pi.smul_apply, curlLinear_apply]
  have hcurl_add (Y Y' : LatticeLink (ι → ZMod (towerSize L N k)) ι → A)
      (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) :
      curlC (Pi.single · 1) (Y + Y') p =
        curlC (Pi.single · 1) Y p + curlC (Pi.single · 1) Y' p := by
    rw [← curlLinear_apply, map_add, Pi.add_apply, curlLinear_apply, curlLinear_apply]
  have huc (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) (hp : p.site ∈ Rg k) :
      ‖curlC (Pi.single · 1) u p‖ ≤ η ^ 2 := by
    rw [hu, hcurl_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs0, inv_mul_le_iff₀ hs0]
    linarith [hWc p hp]
  have hsu : (s : ℂ) • u = W := by rw [hu, smul_smul, mul_inv_cancel₀ hsc, one_smul]
  have hball (t : ℂ) (ht : ‖t‖ < R) : AnalyticAt ℂ F (Z₀ + t • u) ∧
      (∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι, c.site ∈ Rg m →
        ‖F (Z₀ + t • u) c‖ ≤ (L : ℝ) ^ (k - m : ℕ) * η * M) ∧
      ∀ P : LatticePlaquette (ι → ZMod (towerSize L N m)) ι, P.site ∈ Rg m →
        (∀ ν, P.site + Pi.single ν 1 ∈ Rg m) →
        ‖curlC (Pi.single · 1) (F (Z₀ + t • u)) P‖ ≤ ((L : ℝ) ^ (k - m : ℕ) * η) ^ 2 * M := by
   have h := hB N Rg hN k m hR0' hRg η hη hσ1 (Z₀ + t • u)
    (fun l hl ↦ by
      have h1 := hZl l hl
      have h2 := hul l hl
      calc ‖(Z₀ + t • u) l‖ ≤ ‖Z₀ l‖ + ‖t‖ * ‖u l‖ := by
            rw [Pi.add_apply, Pi.smul_apply]
            exact (norm_add_le _ _).trans (by rw [norm_smul])
        _ ≤ η * (rb / 5) + R * η := by gcongr
        _ = η * rb := by rw [hR]; ring)
    (fun p hp ↦ by
      have h1 := hZc p hp
      have h2 := huc p hp
      calc ‖curlC (Pi.single · 1) (Z₀ + t • u) p‖ ≤ ‖curlC (Pi.single · 1) Z₀ p‖ +
            ‖t‖ * ‖curlC (Pi.single · 1) u p‖ := by
            rw [hcurl_add, hcurl_smul]
            exact (norm_add_le _ _).trans (by rw [norm_smul])
        _ ≤ η ^ 2 * (rb / 5) + R * η ^ 2 := by gcongr
        _ = η ^ 2 * rb := by rw [hR]; ring)
   simp only [hFY] at h
   exact h
  have hZ₀eq : Z₀ + (0 : ℂ) • u = Z₀ := by rw [zero_smul, add_zero]
  have han₀ : AnalyticAt ℂ F Z₀ := by
    have h := (hball 0 (by rw [norm_zero]; exact hR0)).1
    rwa [hZ₀eq] at h
  refine ⟨han₀, ?_, ?_⟩
  · intro c hc
    have hdiff : DifferentiableAt ℂ F Z₀ := han₀.differentiableAt
    have hgan (t : ℂ) (ht : ‖t‖ < R) : AnalyticAt ℂ (fun Y ↦ F Y c) (Z₀ + t • u) :=
      analyticAt_pi_iff.1 (hball t ht).1 c
    have hgM (t : ℂ) (ht : ‖t‖ < R) : ‖F (Z₀ + t • u) c‖ ≤ σ * M := by
      have h := (hball t ht).2.1 c hc
      rw [hσ]
      linarith
    have hd : ∀ v, fderiv ℂ (fun Y ↦ F Y c) Z₀ v = fderiv ℂ F Z₀ v c := fun v ↦ by
      rw [fderiv_apply hdiff c]
      rfl
    have h1 := norm_fderiv_line_le hR0 hgan hgM
    have h2 := norm_sub_sub_fderiv_line_le hR0 hgan hgM (t := (s : ℂ))
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, hR]; linarith)
    rw [hsu, hd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at h2
    rw [hd] at h1
    constructor
    · rw [← hsu, map_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs0]
      calc s * ‖fderiv ℂ F Z₀ u c‖ ≤ s * (2 * (σ * M) / R) := mul_le_mul_of_nonneg_left h1 hs0.le
        _ = 2 * M / R * s * σ := by ring
        _ ≤ max (2 * M / R) (8 * M / R ^ 2) * s * σ := by
            gcongr
            exact le_max_left _ _
    · simp only [Pi.sub_apply]
      calc _ ≤ 8 * (σ * M) / R ^ 2 * s ^ 2 := h2
        _ = 8 * M / R ^ 2 * s ^ 2 * σ := by ring
        _ ≤ max (2 * M / R) (8 * M / R ^ 2) * s ^ 2 * σ := by
            gcongr
            exact le_max_right _ _
  · intro P hP0 hPν
    have hdiff : DifferentiableAt ℂ F Z₀ := han₀.differentiableAt
    set K := curlCLM (A := A) (fun i : ι ↦ Pi.single i (1 : ZMod (towerSize L N m))) with hK
    have hKF : DifferentiableAt ℂ (fun Y ↦ K (F Y)) Z₀ := K.differentiableAt.comp _ hdiff
    have hgan (t : ℂ) (ht : ‖t‖ < R) : AnalyticAt ℂ (fun Y ↦ K (F Y) P) (Z₀ + t • u) :=
      analyticAt_pi_iff.1 ((K.analyticAt _).comp (hball t ht).1) P
    have hgM (t : ℂ) (ht : ‖t‖ < R) : ‖K (F (Z₀ + t • u)) P‖ ≤ σ ^ 2 * M := by
      rw [hK, curlCLM_apply]
      have h := (hball t ht).2.2 P hP0 hPν
      rw [hσ]
      linarith
    have hd : ∀ v, fderiv ℂ (fun Y ↦ K (F Y) P) Z₀ v =
        curlC (Pi.single · 1) (fderiv ℂ F Z₀ v) P := fun v ↦ by
      rw [fderiv_apply hKF P]
      change fderiv ℂ (fun Y ↦ K (F Y)) Z₀ v P = _
      have hc : HasFDerivAt (fun Y ↦ K (F Y)) (K.comp (fderiv ℂ F Z₀)) Z₀ :=
        K.hasFDerivAt.comp Z₀ hdiff.hasFDerivAt
      rw [hc.fderiv]
      rfl
    have h1 := norm_fderiv_line_le hR0 hgan hgM
    have h2 := norm_sub_sub_fderiv_line_le hR0 hgan hgM (t := (s : ℂ))
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, hR]; linarith)
    rw [hsu, hd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at h2
    rw [hd] at h1
    constructor
    · have hsm : curlC (Pi.single · 1) ((s : ℂ) • fderiv ℂ F Z₀ u) P =
          (s : ℂ) • curlC (Pi.single · 1) (fderiv ℂ F Z₀ u) P := by
        rw [← curlLinear_apply, map_smul, Pi.smul_apply, curlLinear_apply]
      rw [← hsu, map_smul, hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      calc s * ‖curlC (Pi.single · 1) (fderiv ℂ F Z₀ u) P‖ ≤ s * (2 * (σ ^ 2 * M) / R) :=
            mul_le_mul_of_nonneg_left h1 hs0.le
        _ = 2 * M / R * s * σ ^ 2 := by ring
        _ ≤ max (2 * M / R) (8 * M / R ^ 2) * s * σ ^ 2 := by
            gcongr
            exact le_max_left _ _
    · have hsub : curlC (Pi.single · 1) (F (Z₀ + W) - F Z₀ - fderiv ℂ F Z₀ W) P =
          K (F (Z₀ + W)) P - K (F Z₀) P - curlC (Pi.single · 1) (fderiv ℂ F Z₀ W) P := by
        rw [hK, curlCLM_apply, curlCLM_apply, ← curlLinear_apply, map_sub, map_sub]
        rfl
      rw [hsub]
      calc _ ≤ 8 * (σ ^ 2 * M) / R ^ 2 * s ^ 2 := h2
        _ = 8 * M / R ^ 2 * s ^ 2 * σ ^ 2 := by ring
        _ ≤ max (2 * M / R) (8 * M / R ^ 2) * s ^ 2 * σ ^ 2 := by
            gcongr
            exact le_max_right _ _


variable (A L) in
/-- **CMP 98 Proposition 4 on a region of the tower, uniformly in the depth and the volume**
(`exists_regionLevelLogC_curlBall` at the coarsest level): there are `r > 0` and `C`, depending on
`d`, `L ≥ 2` and `A` only, such that for `L^k η ≤ 1`, a background `Z₀` and a field `W` bounded on
the region at the radii `r` and `s ≤ r`, the cut tower is analytic at `Z₀`, and on the coarse links
based in `Rg 0` and the coarse plaquettes whose links are based in `Rg 0` its linear part at `Z₀`
is at most `C s σ` (curls `C s σ²`) and its quadratic remainder at most `C s² σ` (curls
`C s² σ²`), `σ = L^k η`. -/
theorem exists_regionIterCoarseLogC_curlBall (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N] (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (Rg 0).Nonempty → ∀ k : ℕ,
      (∀ j < k, ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ η : ℝ, 0 < η → (L : ℝ) ^ k * η ≤ 1 →
      ∀ (Z₀ W : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (s : ℝ), 0 < s → s ≤ r →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
        (l.site ∈ Rg k ∨ ∃ ν, l.site - Pi.single ν 1 ∈ Rg k) → ‖Z₀ l‖ ≤ η * r) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖curlC (Pi.single · 1) Z₀ p‖ ≤ η ^ 2 * r) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
        (l.site ∈ Rg k ∨ ∃ ν, l.site - Pi.single ν 1 ∈ Rg k) → ‖W l‖ ≤ η * s) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * s) →
      AnalyticAt ℂ (regionIterCoarseLogC A L N Rg k) Z₀ ∧
      (∀ c : LatticeLink (ι → ZMod N) ι, c.site ∈ Rg 0 →
        ‖fderiv ℂ (regionIterCoarseLogC A L N Rg k) Z₀ W c‖ ≤ C * s * ((L : ℝ) ^ k * η) ∧
        ‖(regionIterCoarseLogC A L N Rg k (Z₀ + W) - regionIterCoarseLogC A L N Rg k Z₀ -
          fderiv ℂ (regionIterCoarseLogC A L N Rg k) Z₀ W) c‖ ≤
            C * s ^ 2 * ((L : ℝ) ^ k * η)) ∧
      ∀ P : LatticePlaquette (ι → ZMod N) ι, P.site ∈ Rg 0 →
        (∀ ν, P.site + Pi.single ν 1 ∈ Rg 0) →
        ‖curlC (Pi.single · 1) (fderiv ℂ (regionIterCoarseLogC A L N Rg k) Z₀ W) P‖ ≤
            C * s * ((L : ℝ) ^ k * η) ^ 2 ∧
        ‖curlC (Pi.single · 1) (regionIterCoarseLogC A L N Rg k (Z₀ + W) -
          regionIterCoarseLogC A L N Rg k Z₀ -
            fderiv ℂ (regionIterCoarseLogC A L N Rg k) Z₀ W) P‖ ≤
            C * s ^ 2 * ((L : ℝ) ^ k * η) ^ 2 := by
  obtain ⟨r, hr, C, hC, hB⟩ := exists_regionLevelLogC_curlBall (ι := ι) A L hL
  refine ⟨r, hr, C, hC, fun N _ Rg hN hR0 k hRg η hη hσ1 Z₀ W s hs0 hsr hZl hZc hWl hWc ↦ ?_⟩
  have e : k - ((0 : Fin (k + 1)) : ℕ) = k := by simp
  have h := hB N Rg hN k 0 hR0 (fun j _ hj ↦ hRg j hj) η hη (by rw [e]; exact hσ1) Z₀ W s hs0
    hsr hZl hZc hWl hWc
  rw [e] at h
  exact h

end Remainder

end LatticeGauge
