/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRegionRemainder

/-!
# The relative average at a background, on a region of the tower, at every level (AVG-X (b), 3)

The relative average of level `m` (CMP 99a (1.20) at the level `m` of the tower, in Bałaban's
chart) on the links of level `m` based in `Rg m`, from hypotheses on the region only: the
background `Z₀` and the relative field `W` bounded on the links based in `Rg k` or one step above
it (`regionLinks`) and in curl on the plaquettes based in `Rg k`.

* `relativeLevelLogC A L N k Z₀ W m`: the relative average at the level `m` of the tower,
  `mulChart (-M(Z₀)) (M(mulChart Z₀ W))` with `M = levelLogC A L N k · m`; at the coarsest level
  it is `relativeIterCoarseLogC` (`relativeLevelLogC_zero`).
* `exists_relativeLevelLogC_region`: there are `r > 0` and `C`, depending on `d`, `L ≥ 2`, `A`
  only, such that on every link `c` of level `m` based in `Rg m` the relative average of level `m`
  vanishes at `0`, is analytic in the relative field, and `‖Q(Z₀, W) c‖ ≤ C s σ`,
  `‖Q(Z₀, W) c - Q(Z₀, ·)′(0) W c‖ ≤ C s² σ` for `W` in the local ball of radius `s ≤ r`,
  `σ = L^{k-m} η`; `exists_relativeIterCoarseLogC_region` is its coarsest level.

**Proof.** On `c` the relative average is the coarse chart at `c` of the cut average
(`regionLevelLogC`) of the fine chart cut to the links of the region (locality,
`regionLevelLogC_apply_of_mem`, `levelLogC_apply_congr_of_region`). The fine chart keeps
the local balls (`norm_indicator_mulChart_le`, from `exists_norm_mulChart_sub_sub_le` link by link),
the cut average is analytic and small there (`exists_regionLevelLogC_curlBall` at the flat
field), and the coarse chart on `c` is analytic and bounded on small values
(`analyticAt_mulChart_apply`, `norm_mulChart_apply_le`). The estimates are the Cauchy estimates
along the complex line through `0` in the direction of `W`.
-/

@[expose] public section

open Complex Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### The charts on small values -/

section Charts

variable {M : ℕ}

variable (M) in
/-- **The links of the plaquettes based in a set of sites**: the links based in the set or one
step above it. -/
def regionLinks (R : Set (ι → ZMod M)) : Set (LatticeLink (ι → ZMod M) ι) :=
  {l | l.site ∈ R ∨ ∃ ν, l.site - Pi.single ν 1 ∈ R}

omit [Fintype ι] in
theorem mem_regionLinks_of_mem_pathLinks {R : Set (ι → ZMod M)}
    {p : LatticePlaquette (ι → ZMod M) ι} (hp : p.site ∈ R)
    {l : LatticeLink (ι → ZMod M) ι} (hl : l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p)) :
    l ∈ regionLinks M R := by
  rcases site_mem_of_mem_pathLinks_plaquetteWord hl with h | ⟨ν, h⟩
  · exact Or.inl (h ▸ hp)
  · exact Or.inr ⟨ν, h ▸ hp⟩

omit [Fintype ι] [LinearOrder ι] in
/-- **The chart at one link is analytic on small values**. -/
theorem analyticAt_mulChart_apply {Y : Type*} {ρB ρ₁ : ℝ}
    (hlogan : AnalyticOnNhd ℂ (NormedSpace.localLog ℂ A) (ball 1 ρ₁))
    (hB : ∀ (a b : A), ‖a‖ ≤ ρB → ‖b‖ ≤ ρB →
      ‖NormedSpace.exp (I • b) * NormedSpace.exp (I • a) - 1‖ < ρ₁)
    (a₀ b : A) (ha : ‖a₀‖ ≤ ρB) (hb : ‖b‖ ≤ ρB) (l : Y) :
    AnalyticAt ℂ (fun b' : A ↦ mulChart (fun _ : Y ↦ a₀) (fun _ ↦ b') l) b := by
  have hl : AnalyticAt ℂ (NormedSpace.localLog ℂ A)
      (NormedSpace.exp (I • b) * NormedSpace.exp (I • a₀)) :=
    hlogan _ (by rw [mem_ball, dist_eq_norm]; exact hB a₀ b ha hb)
  have hI : AnalyticAt ℂ (fun b' : A ↦ I • b') b := analyticAt_id.fun_const_smul
  have he : AnalyticAt ℂ (fun b' : A ↦ NormedSpace.exp (I • b') * NormedSpace.exp (I • a₀)) b :=
    (AnalyticAt.comp (g := NormedSpace.exp) (f := fun b' : A ↦ I • b')
      (NormedSpace.exp_analytic (I • b)) hI).mul analyticAt_const
  exact (AnalyticAt.comp (g := NormedSpace.localLog ℂ A)
    (f := fun b' : A ↦ NormedSpace.exp (I • b') * NormedSpace.exp (I • a₀)) hl
      he).fun_const_smul.fun_neg

omit [Fintype ι] [LinearOrder ι] in
/-- **The chart at one link is bounded on small values**:
`‖mulChart a₀ b‖ ≤ ‖b‖ + ‖a₀‖ + C ‖b‖ ‖a₀‖`. -/
theorem norm_mulChart_apply_le {Y : Type*} {CB : ℝ} (Z₀ B : Y → A) (l : Y)
    (h : ‖mulChart Z₀ B l - B l - Z₀ l‖ ≤ CB * ‖B l‖ * ‖Z₀ l‖) :
    ‖mulChart Z₀ B l‖ ≤ ‖B l‖ + ‖Z₀ l‖ + CB * ‖B l‖ * ‖Z₀ l‖ := by
  have e : mulChart Z₀ B l = (mulChart Z₀ B l - B l - Z₀ l) + B l + Z₀ l := by abel
  rw [e]
  have n1 := norm_add_le (mulChart Z₀ B l - B l - Z₀ l + B l) (Z₀ l)
  have n2 := norm_add_le (mulChart Z₀ B l - B l - Z₀ l) (B l)
  linarith

/-- **The fine chart cut to the links of a region keeps the local balls**: with the constants of
`exists_norm_mulChart_sub_sub_le`, for a background `Z₀` of the local ball of radius `ρ` and a
field `Y` of the local ball of radius `t ≤ ρ`, `4 C ρ ≤ 1`, the chart `mulChart Z₀ Y` cut to the
links of the region is analytic in `Y` and lies in the local ball of radius `3 ρ`. -/
theorem norm_indicator_mulChart_le {M : ℕ} [NeZero M] {R : Set (ι → ZMod M)}
    {ρB CB ρ₁ ρ η t : ℝ}
    (hlogan : AnalyticOnNhd ℂ (NormedSpace.localLog ℂ A) (ball 1 ρ₁))
    (hB₁ : ∀ (a b : A), ‖a‖ ≤ ρB → ‖b‖ ≤ ρB →
      ‖NormedSpace.exp (I • b) * NormedSpace.exp (I • a) - 1‖ < ρ₁)
    (hB : ∀ (Z₀ B : LatticeLink (ι → ZMod M) ι → A) (l : LatticeLink (ι → ZMod M) ι),
      ‖Z₀ l‖ ≤ ρB → ‖B l‖ ≤ ρB → ‖mulChart Z₀ B l - B l - Z₀ l‖ ≤ CB * ‖B l‖ * ‖Z₀ l‖)
    (hCB : 0 ≤ CB) (hρ0 : 0 < ρ) (hρB : ρ ≤ ρB) (hρC : 4 * CB * ρ ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (Z₀ Y : LatticeLink (ι → ZMod M) ι → A)
    (hZl : ∀ l ∈ regionLinks M R, ‖Z₀ l‖ ≤ η * ρ)
    (hZc : ∀ p : LatticePlaquette (ι → ZMod M) ι, p.site ∈ R →
      ‖curlC (Pi.single · 1) Z₀ p‖ ≤ η ^ 2 * ρ)
    (ht0 : 0 ≤ t) (htρ : t ≤ ρ) (hYl : ∀ l ∈ regionLinks M R, ‖Y l‖ ≤ η * t)
    (hYc : ∀ p : LatticePlaquette (ι → ZMod M) ι, p.site ∈ R →
      ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * t) :
    AnalyticAt ℂ (fun Y' ↦ (regionLinks M R).indicator (mulChart Z₀ Y')) Y ∧
      (∀ l, ‖(regionLinks M R).indicator (mulChart Z₀ Y) l‖ ≤ η * (3 * ρ)) ∧
      ∀ p : LatticePlaquette (ι → ZMod M) ι, p.site ∈ R →
        ‖curlC (Pi.single · 1) ((regionLinks M R).indicator (mulChart Z₀ Y)) p‖ ≤
          η ^ 2 * (3 * ρ) := by
  set S := regionLinks M R with hS
  have hηρ : η * ρ ≤ ρB := (mul_le_of_le_one_left hρ0.le hη1).trans hρB
  have hZρ (l : LatticeLink (ι → ZMod M) ι) (hl : l ∈ S) : ‖Z₀ l‖ ≤ ρB := (hZl l hl).trans hηρ
  have hYρ (l : LatticeLink (ι → ZMod M) ι) (hl : l ∈ S) : ‖Y l‖ ≤ ρB :=
    (hYl l hl).trans ((mul_le_mul_of_nonneg_left htρ hη.le).trans hηρ)
  have hCρ : CB * ρ ≤ 1 / 4 := by linarith
  -- the defect of the chart on the links of the region
  have hD (l : LatticeLink (ι → ZMod M) ι) (hl : l ∈ S) :
      ‖mulChart Z₀ Y l - Y l - Z₀ l‖ ≤ η ^ 2 * (ρ / 4) := by
    refine (hB Z₀ Y l (hZρ l hl) (hYρ l hl)).trans ?_
    have h3 : CB * ‖Y l‖ * ‖Z₀ l‖ ≤ CB * (η * t) * (η * ρ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hYl l hl) hCB) (hZl l hl) (norm_nonneg _)
        (mul_nonneg hCB (mul_nonneg hη.le ht0))
    have h5 : t * (CB * ρ) ≤ ρ / 4 := by
      have := mul_le_mul htρ hCρ (mul_nonneg hCB hρ0.le) hρ0.le
      linarith
    have e : CB * (η * t) * (η * ρ) = η ^ 2 * (t * (CB * ρ)) := by ring
    rw [e] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg η))
  have hη2 : η ^ 2 ≤ η := by
    have := mul_le_of_le_one_left hη.le hη1
    rwa [← sq] at this
  refine ⟨?_, fun l ↦ ?_, fun p hp ↦ ?_⟩
  · refine analyticAt_pi_iff.2 fun l ↦ ?_
    by_cases hl : l ∈ S
    · simp only [Set.indicator_of_mem hl]
      exact AnalyticAt.comp (g := fun b' : A ↦ mulChart (fun _ : LatticeLink (ι → ZMod M) ι ↦ Z₀ l)
          (fun _ ↦ b') l) (f := fun W' : LatticeLink (ι → ZMod M) ι → A ↦ W' l)
        (analyticAt_mulChart_apply hlogan hB₁ _ _ (hZρ l hl) (hYρ l hl) l)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ A)
          l).analyticAt Y)
    · simp only [Set.indicator_of_notMem hl]
      exact analyticAt_const
  · by_cases hl : l ∈ S
    · rw [Set.indicator_of_mem hl]
      have h := norm_mulChart_apply_le Z₀ Y l (hB Z₀ Y l (hZρ l hl) (hYρ l hl))
      have hd := hD l hl
      have hy := hYl l hl
      have hz := hZl l hl
      have h6 : η ^ 2 * (ρ / 4) ≤ η * (ρ / 4) := mul_le_mul_of_nonneg_right hη2 (by positivity)
      have h7 : η * t ≤ η * ρ := mul_le_mul_of_nonneg_left htρ hη.le
      have h8 : η * (ρ / 4) ≤ η * ρ := mul_le_mul_of_nonneg_left (by linarith) hη.le
      have e : mulChart Z₀ Y l = (mulChart Z₀ Y l - Y l - Z₀ l) + Y l + Z₀ l := by abel
      rw [e]
      have n1 := norm_add_le (mulChart Z₀ Y l - Y l - Z₀ l + Y l) (Z₀ l)
      have n2 := norm_add_le (mulChart Z₀ Y l - Y l - Z₀ l) (Y l)
      linarith
    · rw [Set.indicator_of_notMem hl, norm_zero]
      positivity
  · rw [(curlC_indicator_of_mem _ p fun l hl ↦ mem_regionLinks_of_mem_pathLinks hp hl).1]
    have hS₁ : (⟨p.site, p.dir1⟩ : LatticeLink _ ι) ∈ S := Or.inl hp
    have hS₂ : (⟨p.site + Pi.single p.dir1 1, p.dir2⟩ : LatticeLink _ ι) ∈ S :=
      Or.inr ⟨p.dir1, by simpa using hp⟩
    have hS₃ : (⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : LatticeLink _ ι) ∈ S :=
      Or.inr ⟨p.dir2, by simpa using hp⟩
    have hS₄ : (⟨p.site, p.dir2⟩ : LatticeLink _ ι) ∈ S := Or.inl hp
    set D : LatticeLink (ι → ZMod M) ι → A := fun l ↦ mulChart Z₀ Y l - Y l - Z₀ l with hDdef
    have e : curlC (Pi.single · 1) (mulChart Z₀ Y) p = curlC (Pi.single · 1) Y p +
        curlC (Pi.single · 1) Z₀ p + (D ⟨p.site, p.dir1⟩ +
          D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ - D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ -
          D ⟨p.site, p.dir2⟩) := by
      simp only [curlC_eq_sub, hDdef]
      abel
    rw [e]
    have hYp := hYc p hp
    have hZp := hZc p hp
    have d₁ := hD _ hS₁
    have d₂ := hD _ hS₂
    have d₃ := hD _ hS₃
    have d₄ := hD _ hS₄
    have n1 := norm_sub_le (D ⟨p.site, p.dir1⟩ + D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
      D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) (D ⟨p.site, p.dir2⟩)
    have n2 := norm_sub_le (D ⟨p.site, p.dir1⟩ + D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
      (D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)
    have n3 := norm_add_le (D ⟨p.site, p.dir1⟩) (D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
    have n4 := norm_add_le (curlC (Pi.single · 1) Y p + curlC (Pi.single · 1) Z₀ p)
      (D ⟨p.site, p.dir1⟩ + D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
        D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - D ⟨p.site, p.dir2⟩)
    have n5 := norm_add_le (curlC (Pi.single · 1) Y p) (curlC (Pi.single · 1) Z₀ p)
    have h7 : η ^ 2 * t ≤ η ^ 2 * ρ := mul_le_mul_of_nonneg_left htρ (sq_nonneg η)
    linarith

end Charts

/-! ### The cut tower near the flat field -/

section Small

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- **The cut averages of the flat field are flat.** -/
theorem regionLevelLogC_zero_field [NeZero L] {N : ℕ} [NeZero N]
    (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))) :
    ∀ (k : ℕ) (m : Fin (k + 1)), regionLevelLogC A L N Rg k 0 m = 0
  | 0, m => by
    obtain rfl : m = Fin.last 0 := Fin.ext (Nat.lt_one_iff.1 m.isLt)
    exact regionLevelLogC_last Rg 0 0
  | k + 1, m => by
    induction m using Fin.lastCases with
    | last => exact regionLevelLogC_last Rg (k + 1) 0
    | cast m =>
      have h0 : coarseLogC L (towerSize L N k) ({l | l.site ∈ Rg (k + 1)}.indicator
          (0 : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → A)) = 0 := by
        convert coarseLogC_zero (A := A) (ι := ι) (L := L) (N := towerSize L N k) using 2
        funext l
        exact Set.indicator_apply_eq_zero.2 fun _ ↦ rfl
      rw [regionLevelLogC_succ_castSucc, h0]
      exact regionLevelLogC_zero_field Rg k m

omit [NeZero L] in
/-- **The cut tower of the flat field is flat.** -/
theorem regionIterCoarseLogC_zero_field [NeZero L] {N : ℕ} [NeZero N]
    (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))) (k : ℕ) :
    regionIterCoarseLogC A L N Rg k 0 = 0 :=
  regionLevelLogC_zero_field Rg k 0

variable (A L) in
/-- **The cut average of level `m` is analytic and small on the local balls**: there are `r > 0`
and `C`, depending on `d`, `L ≥ 2` and `A` only, such that for a field of the local ball of radius
`t ≤ r` the cut average of level `m` is analytic at the field and its links based in `Rg m` are at
most `C t σ`, `σ = L^{k-m} η`. -/
theorem exists_norm_regionLevelLogC_apply_le (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N] (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → ∀ (k : ℕ) (m : Fin (k + 1)),
      (Rg m).Nonempty →
      (∀ j, (m : ℕ) ≤ j → j < k → ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ η : ℝ, 0 < η → (L : ℝ) ^ (k - m : ℕ) * η ≤ 1 →
      ∀ (Y : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (t : ℝ), 0 < t → t ≤ r →
      (∀ l ∈ regionLinks (towerSize L N k) (Rg k), ‖Y l‖ ≤ η * t) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * t) →
      AnalyticAt ℂ (fun Y' ↦ regionLevelLogC A L N Rg k Y' m) Y ∧
      ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι, c.site ∈ Rg m →
        ‖regionLevelLogC A L N Rg k Y m c‖ ≤ C * t * ((L : ℝ) ^ (k - m : ℕ) * η) := by
  obtain ⟨rQ, hrQ, CQ, hCQ, hQ⟩ := exists_regionLevelLogC_curlBall (ι := ι) A L hL
  refine ⟨min rQ 1, lt_min hrQ one_pos, 2 * CQ, by positivity,
    fun N _ Rg hN k m hR0 hRg η hη hσ1 Y t ht0 htr hYl hYc ↦ ?_⟩
  have htQ : t ≤ rQ := htr.trans (min_le_left _ _)
  have ht1 : t ≤ 1 := htr.trans (min_le_right _ _)
  have hcurl0 (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) :
      curlC (Pi.single · 1) (0 : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) p = 0 := by
    simp [curlC_eq_sub]
  have hYr (l : LatticeLink (ι → ZMod (towerSize L N k)) ι)
      (hl : l ∈ regionLinks (towerSize L N k) (Rg k)) : ‖Y l‖ ≤ η * rQ :=
    (hYl l hl).trans (mul_le_mul_of_nonneg_left htQ hη.le)
  have hYrc (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) (hp : p.site ∈ Rg k) :
      ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * rQ :=
    (hYc p hp).trans (mul_le_mul_of_nonneg_left htQ (sq_nonneg η))
  have hY₀ := hQ N Rg hN k m hR0 hRg η hη hσ1 Y Y t ht0 htQ hYr hYrc hYl hYc
  have h0₀ := hQ N Rg hN k m hR0 hRg η hη hσ1 0 Y t ht0 htQ
    (fun l _ ↦ by simp only [Pi.zero_apply, norm_zero]; positivity)
    (fun p _ ↦ by rw [hcurl0, norm_zero]; positivity) hYl hYc
  refine ⟨hY₀.1, fun c hc ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h0₀.2.1 c hc
  rw [zero_add, regionLevelLogC_zero_field, sub_zero] at h2
  have e : regionLevelLogC A L N Rg k Y m c =
      (regionLevelLogC A L N Rg k Y m - fderiv ℂ (fun Y' ↦ regionLevelLogC A L N Rg k Y' m) 0 Y) c +
        fderiv ℂ (fun Y' ↦ regionLevelLogC A L N Rg k Y' m) 0 Y c := by
    simp only [Pi.sub_apply, sub_add_cancel]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hσ0 : 0 ≤ (L : ℝ) ^ (k - m : ℕ) * η := by positivity
  have ht2 : CQ * t ^ 2 * ((L : ℝ) ^ (k - m : ℕ) * η) ≤ CQ * t * ((L : ℝ) ^ (k - m : ℕ) * η) := by
    have : t ^ 2 ≤ t := by
      have := mul_le_of_le_one_left ht0.le ht1
      rwa [← sq] at this
    have := mul_le_mul_of_nonneg_left this hCQ
    exact mul_le_mul_of_nonneg_right (by linarith) hσ0
  have e2 : 2 * CQ * t * ((L : ℝ) ^ (k - m : ℕ) * η) =
      CQ * t * ((L : ℝ) ^ (k - m : ℕ) * η) + CQ * t * ((L : ℝ) ^ (k - m : ℕ) * η) := by ring
  rw [e2]
  linarith

end Small

/-! ### The relative average on a region -/

section RegionRelative

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- **The relative average of level `m`** (CMP 99a (1.20) at the level `m` of the tower, in
Bałaban's chart): `mulChart (-M(Z₀)) (M(mulChart Z₀ W))`, `M = levelLogC A L N k · m` the
average of `k - m` steps. At the coarsest level it is `relativeIterCoarseLogC`
(`relativeLevelLogC_zero`). -/
noncomputable def relativeLevelLogC (N k : ℕ)
    (Z₀ W : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (m : Fin (k + 1)) :
    LatticeLink (ι → ZMod (towerSize L N m)) ι → A :=
  mulChart (-levelLogC A L N k Z₀ m) (levelLogC A L N k (mulChart Z₀ W) m)

omit [NeZero L] in
theorem relativeLevelLogC_zero {N : ℕ} (k : ℕ)
    (Z₀ W : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
    relativeLevelLogC A L N k Z₀ W 0 = relativeIterCoarseLogC A L N k Z₀ W := by
  simp only [relativeLevelLogC, relativeIterCoarseLogC, levelLogC_zero]
  rfl

variable (A L) in
/-- **AVG-X on a region of the tower, at every level**: there are `r > 0` and `C`, depending on
`d`, `L ≥ 2`, `A` only, such that on every link `c` of level `m` based in `Rg m` the relative
average of level `m` vanishes at `0`, is analytic in the relative field, and
`‖Q(Z₀, W) c‖ ≤ C s σ`, `‖Q(Z₀, W) c - Q(Z₀, ·)′(0) W c‖ ≤ C s² σ` for `W` in the local ball of
radius `s ≤ r`, `σ = L^{k-m} η`. -/
theorem exists_relativeLevelLogC_region (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N] (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → ∀ (k : ℕ) (m : Fin (k + 1)),
      (Rg m).Nonempty →
      (∀ j, (m : ℕ) ≤ j → j < k → ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ η : ℝ, 0 < η → (L : ℝ) ^ (k - m : ℕ) * η ≤ 1 →
      ∀ (Z₀ W : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (s : ℝ), 0 < s → s ≤ r →
      (∀ l ∈ regionLinks (towerSize L N k) (Rg k), ‖Z₀ l‖ ≤ η * r) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖curlC (Pi.single · 1) Z₀ p‖ ≤ η ^ 2 * r) →
      (∀ l ∈ regionLinks (towerSize L N k) (Rg k), ‖W l‖ ≤ η * s) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * s) →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι, c.site ∈ Rg m →
        relativeLevelLogC A L N k Z₀ 0 m c = 0 ∧
        AnalyticAt ℂ (fun W' ↦ relativeLevelLogC A L N k Z₀ W' m c) W ∧
        ‖relativeLevelLogC A L N k Z₀ W m c‖ ≤ C * s * ((L : ℝ) ^ (k - m : ℕ) * η) ∧
        ‖relativeLevelLogC A L N k Z₀ W m c -
          fderiv ℂ (fun W' ↦ relativeLevelLogC A L N k Z₀ W' m c) 0 W‖ ≤
            C * s ^ 2 * ((L : ℝ) ^ (k - m : ℕ) * η) := by
  obtain ⟨ρB, hρB, CB, hCB, ρ₁, hρ₁, hlogan, hBf⟩ := exists_norm_mulChart_sub_sub_le A
  obtain ⟨rS, hrS, CS, hCS, hSm⟩ := exists_norm_regionLevelLogC_apply_le (ι := ι) A L hL
  -- the radii
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (min (rS / 3) ρB) (min (1 / (4 * CB + 1))
      (ρB / (3 * CS + 1))) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ lt_min (lt_min (by positivity) hρB)
    (lt_min (by positivity) (by positivity))
  have hρ₁ : ρ ≤ min (rS / 3) ρB := hρ ▸ min_le_left _ _
  have hρ₂ : ρ ≤ min (1 / (4 * CB + 1)) (ρB / (3 * CS + 1)) := hρ ▸ min_le_right _ _
  have hρS : 3 * ρ ≤ rS := by linarith [hρ₁.trans (min_le_left _ _)]
  have hρB' : ρ ≤ ρB := hρ₁.trans (min_le_right _ _)
  have hρC : 4 * CB * ρ ≤ 1 := by
    have h := hρ₂.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hρm : 3 * CS * ρ ≤ ρB := by
    have h := hρ₂.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨mS, hmS⟩ : ∃ mS : ℝ, mS = 3 * CS * ρ := ⟨_, rfl⟩
  have hmS0 : 0 ≤ mS := hmS ▸ by positivity
  obtain ⟨Mh, hMh⟩ : ∃ Mh : ℝ, Mh = 2 * mS + CB * mS ^ 2 := ⟨_, rfl⟩
  have hMh0 : 0 ≤ Mh := hMh ▸ by positivity
  refine ⟨ρ / 4, by positivity, max (4 * Mh / ρ) (8 * Mh / ρ ^ 2), le_max_of_le_left
    (by positivity), fun N _ Rg hN k m hR0 hRg η hη hσ1 Z₀ W s hs0 hsr hZl hZc hWl hWc c hc ↦ ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (L : ℝ) ^ (k - m : ℕ) * η := ⟨_, rfl⟩
  rw [← hσ] at hσ1 ⊢
  have hσ0 : 0 < σ := hσ ▸ mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) (k - m)) hη
  have hη1 : η ≤ 1 := by
    have hLk : (1 : ℝ) ≤ (L : ℝ) ^ (k - m : ℕ) := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
    have := le_mul_of_one_le_left hη.le hLk
    linarith [hσ ▸ hσ1]
  -- the charts on the links of the region
  have hB₁ (a b : A) (ha : ‖a‖ ≤ ρB) (hb : ‖b‖ ≤ ρB) :
      ‖NormedSpace.exp (I • b) * NormedSpace.exp (I • a) - 1‖ < ρ₁ :=
    (hBf (fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ a) (fun _ ↦ b) c ha hb).1
  set S := regionLinks (towerSize L N k) (Rg k) with hS
  have hZS (l : LatticeLink (ι → ZMod (towerSize L N k)) ι) (hl : l ∈ S) : ‖Z₀ l‖ ≤ η * ρ :=
    (hZl l hl).trans (mul_le_mul_of_nonneg_left (by linarith) hη.le)
  have hZcS (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) (hp : p.site ∈ Rg k) :
      ‖curlC (Pi.single · 1) Z₀ p‖ ≤ η ^ 2 * ρ :=
    (hZc p hp).trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg η))
  have hΨb := fun (Y : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (t : ℝ) ↦
    norm_indicator_mulChart_le (R := Rg k) hlogan hB₁
      (fun Z₀' B l hz hb ↦ (hBf Z₀' B l hz hb).2.2.1) hCB hρ0 hρB' hρC hη hη1 Z₀ Y hZS hZcS
      (t := t)
  -- the cut tower is small on the local ball of radius `3 ρ`
  have hFsmall (Y : LatticeLink (ι → ZMod (towerSize L N k)) ι → A)
      (hYl : ∀ l, ‖Y l‖ ≤ η * (3 * ρ))
      (hYc : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * (3 * ρ)) :
      AnalyticAt ℂ (fun Y' ↦ regionLevelLogC A L N Rg k Y' m) Y ∧
        ‖regionLevelLogC A L N Rg k Y m c‖ ≤ σ * mS := by
    obtain ⟨h1, h2⟩ := hSm N Rg hN k m hR0 hRg η hη (hσ ▸ hσ1) Y (3 * ρ) (by positivity) hρS
      (fun l _ ↦ hYl l) hYc
    refine ⟨h1, (h2 c hc).trans (le_of_eq ?_)⟩
    rw [hmS, hσ]
    ring
  -- the relative average on `c` through the cut tower
  obtain ⟨V₀c, hV₀c⟩ : ∃ V : A, V = levelLogC A L N k Z₀ m c := ⟨_, rfl⟩
  have hloc (W' : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
      levelLogC A L N k (mulChart Z₀ W') m c =
        regionLevelLogC A L N Rg k (S.indicator (mulChart Z₀ W')) m c := by
    rw [regionLevelLogC_apply_of_mem Rg k m hRg _ c hc]
    refine levelLogC_apply_congr_of_region Rg k m hRg _ _ (fun l hl ↦ ?_) c hc
    have hlS : l ∈ S := Or.inl hl
    rw [Set.indicator_of_mem hlS]
  have hV₀loc : V₀c = regionLevelLogC A L N Rg k (S.indicator (mulChart Z₀ 0)) m c := by
    rw [hV₀c, regionLevelLogC_apply_of_mem Rg k m hRg _ c hc]
    refine levelLogC_apply_congr_of_region Rg k m hRg _ _ (fun l hl ↦ ?_) c hc
    have hlS : l ∈ S := Or.inl hl
    rw [Set.indicator_of_mem hlS]
    exact ((hBf Z₀ 0 l ((hZS l hlS).trans ((mul_le_of_le_one_left hρ0.le hη1).trans hρB'))
      (by simpa using hρB.le)).2.2.2).symm
  obtain ⟨g, hg⟩ : ∃ g : A → A,
      g = fun b ↦
        mulChart (fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ -V₀c) (fun _ ↦ b) c :=
    ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) → A,
      G = fun W' ↦ g (regionLevelLogC A L N Rg k (S.indicator (mulChart Z₀ W')) m c) :=
    ⟨_, rfl⟩
  have hG : (fun W' ↦ relativeLevelLogC A L N k Z₀ W' m c) = G := by
    funext W'
    rw [hGdef, hg]
    simp only [relativeLevelLogC, mulChart, Pi.neg_apply, hloc W', hV₀c]
  have hΨ0b := hΨb 0 0 le_rfl hρ0.le (fun l _ ↦ by simp) (fun p _ ↦ by simp [curlC_eq_sub])
  have hσm : σ * mS ≤ ρB := (mul_le_of_le_one_left hmS0 hσ1).trans (hmS ▸ hρm)
  have hV₀s : ‖V₀c‖ ≤ σ * mS := by
    rw [hV₀loc]
    exact (hFsmall _ hΨ0b.2.1 hΨ0b.2.2).2
  have hV₀B : ‖-V₀c‖ ≤ ρB := by rw [norm_neg]; exact hV₀s.trans hσm
  have hG0 : G 0 = 0 := by
    rw [hGdef]
    dsimp only
    rw [← hV₀loc, hg]
    exact congrFun (mulChart_neg_self (fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ V₀c)) c
  -- the coarse chart on small values
  have hgbound (b : A) (hb : ‖b‖ ≤ σ * mS) : ‖g b‖ ≤ σ * Mh := by
    have hd := norm_mulChart_apply_le
      (fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ -V₀c) (fun _ ↦ b) c
      ((hBf (fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ -V₀c) (fun _ ↦ b) c hV₀B
        (hb.trans hσm)).2.2.1)
    have hgb : g b =
        mulChart (fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ -V₀c) (fun _ ↦ b) c := by
      rw [hg]
    rw [hgb]
    rw [norm_neg] at hd
    have hprod : CB * ‖b‖ * ‖V₀c‖ ≤ CB * (σ * mS) * (σ * mS) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb hCB) hV₀s (norm_nonneg _)
        (mul_nonneg hCB (mul_nonneg hσ0.le hmS0))
    have hσσ : σ * σ ≤ σ := mul_le_of_le_one_left hσ0.le hσ1
    have hσ2 : CB * (σ * mS) * (σ * mS) ≤ σ * (CB * mS ^ 2) :=
      calc CB * (σ * mS) * (σ * mS) = (σ * σ) * (CB * mS ^ 2) := by ring
        _ ≤ σ * (CB * mS ^ 2) :=
          mul_le_mul_of_nonneg_right hσσ (mul_nonneg hCB (sq_nonneg mS))
    have e : σ * Mh = σ * mS + σ * mS + σ * (CB * mS ^ 2) := by rw [hMh]; ring
    rw [e]
    linarith
  -- along the complex line through `0` in the direction of `W`
  obtain ⟨u, hu⟩ : ∃ u : LatticeLink (ι → ZMod (towerSize L N k)) ι → A, u = ((s : ℂ)⁻¹) • W :=
    ⟨_, rfl⟩
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hsu : (s : ℂ) • u = W := by rw [hu, smul_smul, mul_inv_cancel₀ hsc, one_smul]
  have hline (t : ℂ) (ht : ‖t‖ < ρ) : AnalyticAt ℂ G (0 + t • u) ∧ ‖G (0 + t • u)‖ ≤ σ * Mh := by
    rw [zero_add]
    have hlt (l : LatticeLink (ι → ZMod (towerSize L N k)) ι) (hl : l ∈ S) :
        ‖(t • u) l‖ ≤ η * ‖t‖ := by
      rw [Pi.smul_apply, norm_smul, hu, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs0]
      have hw := hWl l hl
      have hw' : s⁻¹ * ‖W l‖ ≤ η := by rw [inv_mul_le_iff₀ hs0]; linarith
      rw [mul_comm η]
      exact mul_le_mul_of_nonneg_left hw' (norm_nonneg t)
    have hct (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) (hp : p.site ∈ Rg k) :
        ‖curlC (Pi.single · 1) (t • u) p‖ ≤ η ^ 2 * ‖t‖ := by
      rw [← curlLinear_apply, map_smul, Pi.smul_apply, curlLinear_apply, norm_smul, hu,
        ← curlLinear_apply, map_smul, Pi.smul_apply, curlLinear_apply, norm_smul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      have hw := hWc p hp
      have hw' : s⁻¹ * ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 := by
        rw [inv_mul_le_iff₀ hs0]; linarith
      rw [mul_comm (η ^ 2)]
      exact mul_le_mul_of_nonneg_left hw' (norm_nonneg t)
    obtain ⟨hΨan, hΨl, hΨc⟩ := hΨb (t • u) ‖t‖ (norm_nonneg _) ht.le hlt hct
    obtain ⟨hFan, hFs⟩ := hFsmall _ hΨl hΨc
    have hgan : AnalyticAt ℂ g (regionLevelLogC A L N Rg k
        (S.indicator (mulChart Z₀ (t • u))) m c) := by
      rw [hg]
      exact analyticAt_mulChart_apply hlogan hB₁ (-V₀c) _ hV₀B (hFs.trans hσm) c
    refine ⟨?_, ?_⟩
    · rw [hGdef]
      exact AnalyticAt.comp (g := g)
        (f := fun W' ↦ regionLevelLogC A L N Rg k (S.indicator (mulChart Z₀ W')) m c) hgan
        (AnalyticAt.comp (g := fun Y ↦ regionLevelLogC A L N Rg k Y m c)
          (analyticAt_pi_iff.1 hFan c) hΨan)
    · rw [hGdef]
      exact hgbound _ hFs
  have hs4 : ‖(s : ℂ)‖ ≤ ρ / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    exact hsr
  have hsnorm : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have h1 := norm_fderiv_line_le hρ0 (fun t ht ↦ (hline t ht).1) (fun t ht ↦ (hline t ht).2)
  have h2 := norm_sub_sub_fderiv_line_le hρ0 (fun t ht ↦ (hline t ht).1)
    (fun t ht ↦ (hline t ht).2) hs4
  rw [zero_add, hsu, hG0, sub_zero, hsnorm] at h2
  have hDW : ‖fderiv ℂ G 0 W‖ ≤ s * (2 * (σ * Mh) / ρ) := by
    rw [← hsu, map_smul, norm_smul, hsnorm]
    exact mul_le_mul_of_nonneg_left h1 hs0.le
  have hsρ : s < ρ := by linarith
  have hCmax : 4 * Mh / ρ ≤ max (4 * Mh / ρ) (8 * Mh / ρ ^ 2) := le_max_left _ _
  have hCmax' : 8 * Mh / ρ ^ 2 ≤ max (4 * Mh / ρ) (8 * Mh / ρ ^ 2) := le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show relativeLevelLogC A L N k Z₀ 0 m c = G 0 from congrFun hG 0]
    exact hG0
  · rw [hG]
    have h := (hline s (by rw [hsnorm]; exact hsρ)).1
    rwa [zero_add, hsu] at h
  · rw [show relativeLevelLogC A L N k Z₀ W m c = G W from congrFun hG W]
    have e : G W = (G W - fderiv ℂ G 0 W) + fderiv ℂ G 0 W := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have hs2 : 8 * (σ * Mh) / ρ ^ 2 * s ^ 2 ≤ s * (2 * (σ * Mh) / ρ) := by
      have hσM : 0 ≤ σ * Mh := mul_nonneg hσ0.le hMh0
      have e1 : 8 * (σ * Mh) / ρ ^ 2 * s ^ 2 = s * (2 * (σ * Mh) / ρ) * (4 * s / ρ) := by
        field_simp
        ring
      rw [e1]
      have h4 : 4 * s / ρ ≤ 1 := by rw [div_le_one hρ0]; linarith
      exact mul_le_of_le_one_right (by positivity) h4
    have e2 : 4 * Mh / ρ * s * σ = 2 * (s * (2 * (σ * Mh) / ρ)) := by ring
    calc _ ≤ 8 * (σ * Mh) / ρ ^ 2 * s ^ 2 + s * (2 * (σ * Mh) / ρ) := add_le_add h2 hDW
      _ ≤ 4 * Mh / ρ * s * σ := by rw [e2]; linarith
      _ ≤ max (4 * Mh / ρ) (8 * Mh / ρ ^ 2) * s * σ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmax hs0.le) hσ0.le
  · rw [show relativeLevelLogC A L N k Z₀ W m c = G W from congrFun hG W, hG]
    calc _ ≤ 8 * (σ * Mh) / ρ ^ 2 * s ^ 2 := h2
      _ = 8 * Mh / ρ ^ 2 * s ^ 2 * σ := by ring
      _ ≤ max (4 * Mh / ρ) (8 * Mh / ρ ^ 2) * s ^ 2 * σ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmax' (sq_nonneg s)) hσ0.le


variable (A L) in
/-- **AVG-X on a region of the tower** (`exists_relativeLevelLogC_region` at the coarsest level):
see the module documentation. -/
theorem exists_relativeIterCoarseLogC_region (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N] (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (Rg 0).Nonempty → ∀ k : ℕ,
      (∀ j < k, ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ η : ℝ, 0 < η → (L : ℝ) ^ k * η ≤ 1 →
      ∀ (Z₀ W : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (s : ℝ), 0 < s → s ≤ r →
      (∀ l ∈ regionLinks (towerSize L N k) (Rg k), ‖Z₀ l‖ ≤ η * r) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖curlC (Pi.single · 1) Z₀ p‖ ≤ η ^ 2 * r) →
      (∀ l ∈ regionLinks (towerSize L N k) (Rg k), ‖W l‖ ≤ η * s) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * s) →
      ∀ c : LatticeLink (ι → ZMod N) ι, c.site ∈ Rg 0 →
        relativeIterCoarseLogC A L N k Z₀ 0 c = 0 ∧
        AnalyticAt ℂ (fun W' ↦ relativeIterCoarseLogC A L N k Z₀ W' c) W ∧
        ‖relativeIterCoarseLogC A L N k Z₀ W c‖ ≤ C * s * ((L : ℝ) ^ k * η) ∧
        ‖relativeIterCoarseLogC A L N k Z₀ W c -
          fderiv ℂ (fun W' ↦ relativeIterCoarseLogC A L N k Z₀ W' c) 0 W‖ ≤
            C * s ^ 2 * ((L : ℝ) ^ k * η) := by
  obtain ⟨r, hr, C, hC, hB⟩ := exists_relativeLevelLogC_region (ι := ι) A L hL
  refine ⟨r, hr, C, hC,
    fun N _ Rg hN hR0 k hRg η hη hσ1 Z₀ W s hs0 hsr hZl hZc hWl hWc c hc ↦ ?_⟩
  have e : k - ((0 : Fin (k + 1)) : ℕ) = k := by simp
  have h := hB N Rg hN k 0 hR0 (fun j _ hj ↦ hRg j hj) η hη (by rw [e]; exact hσ1) Z₀ W s hs0
    hsr hZl hZc hWl hWc c hc
  rw [e] at h
  simp only [relativeLevelLogC_zero] at h
  exact h

end RegionRelative

end LatticeGauge
