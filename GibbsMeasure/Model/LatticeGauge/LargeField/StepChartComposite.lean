/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartLevel

/-!
# The logarithmic composite of normalised steps (T2-1) and the smallness of the cut field (T2-0b)

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985) 17, §D,
(127)–(133): `(1/i) log Ū^k` as a function of `(1/i) log U` is the composition (127) of the
one-step charts, (150) `Q_{j+1}(U₀, ηA) = Q(Ū₀^j, Q_j(U₀, ηA))`, and (130)–(131) keep every level
in the domain of the next chart, uniformly in the depth. At the flat background (`U₀ = 1`), the
§F use of CMP 102b; the regular-background form is owed (T2′).

* `towerStepChart S Y i` — **the logarithmic composite** (127), (150): `stepChart S` applied level
  by level from the finest torus (the recursion of `towerStepUnits`, on the logarithms).
* `IsStepChart.towerStepUnits_expField_eq`, `IsStepChart.towerStepUnits_chart_eq` — while every
  finer level is in the ball of (s1), the composite of the steps at `exp (i Y)` is
  `exp (i towerStepChart S Y i)` (from (s1′) through `IsStepChart.apply_expField`), and its chart
  `-i log` is `towerStepChart S Y i`.
* `IsStepChart.norm_towerStepChart_le` — **T2-1 at the flat background** ((130)–(131)): for
  `‖Y‖ ≤ e` with `8 (8 B / r²) L^{K-j} e ≤ L²` and `2 L^{K-j-1} e ≤ r / 4`, every level
  `m ∈ [j, K]` has `L² ‖a_m‖ ≤ L² L^{K-m} e + 8 (8 B / r²) L^{2(K-m)} e²` and
  `‖a_m‖ ≤ 2 L^{K-m} e` (the one-level lemma `norm_apply_le_of_lineSumKernelBound` at `ε = 0`).
* `layerScale_inv_le_of_mem_cone`, `norm_toFun_le_of_mem_cone` — **T2-0b, the cut field is
  small**: for a domain sequence with separation `(d (d + 3) + 2) L ≤ ϱ` and a link `c` of level
  `j` with an end point in `Λ_{K-j}` (a retained row), every fine site whose site of level `j` is
  `c₋` or `c₊` has spacing at most `L L^{-(K-j)}` (it lies in `Ω_{K-j-1}`), so a field of the
  layered ball of radius `s` is at most `s L L^{-(K-j)}` on the cone of `c` (as in
  `exists_cut_towerNewCoordC_domain`, with the sharp cut of T2-0 in place of the cut-off).
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### The logarithmic composite -/

section Composite

variable {L N K : ℕ}
  (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)

/-- **The logarithmic composite of the steps** (CMP 98 (127), (150) at `U₀ = 1`, where every
`Ū₀^j = 1`; the print's `Q_j` is the level `K - j`; at the flat background, the §F use of CMP 102b;
the regular-background composite is owed with T2′): on a level `i < K` the chart `stepChart S` of
the torus of level `i` applied to the composite of level `i + 1`; the field itself on the finest
level `K` (a cast), and `0` above it (never read). Total through `localLog`: it is `-i log` of the
composite of the steps `towerStepUnits S (exp (i Y)) i` while every finer level lies in the ball
of (s1) (`IsStepChart.towerStepUnits_expField_eq`, `IsStepChart.towerStepUnits_chart_eq`);
elsewhere its value is junk and no statement reads it. T2 is stated for `-i log towerStepUnits`,
not for this function. -/
noncomputable def towerStepChart (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (i : ℕ) :
    LatticeLink (ι → ZMod (towerSize L N i)) ι → A :=
  if i < K then stepChart S (towerSize L N i) (towerStepChart Y (i + 1))
  else if h : i = K then cast (by rw [h]) Y else 0
termination_by K - i

omit [Fintype ι] [LinearOrder ι] in
theorem towerStepChart_of_lt (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {i : ℕ}
    (hi : i < K) :
    towerStepChart S Y i = stepChart S (towerSize L N i) (towerStepChart S Y (i + 1)) := by
  rw [towerStepChart, ite_eq_left hi]

omit [Fintype ι] [LinearOrder ι] in
/-- **Witness**: on the finest level the composite is the field. -/
@[simp]
theorem towerStepChart_self (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    towerStepChart S Y K = Y := by
  rw [towerStepChart, ite_eq_right (lt_irrefl K), dite_eq_left rfl]
  rfl

end Composite

namespace IsStepChart

variable {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- **The composite of the steps is the exponential of the logarithmic composite** (from (s1′)):
if `M₀ ≤ N` and every level `m ∈ (i, K]` of `towerStepChart S Y` is in the ball of radius `r`,
then `towerStepUnits S (exp (i Y)) i = exp (i towerStepChart S Y i)`. -/
theorem towerStepUnits_expField_eq (hS : IsStepChart L M₀ S r B) {N K : ℕ} [NeZero N]
    (hN : M₀ ≤ N) (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {i : ℕ} (hi : i ≤ K)
    (hY : ∀ m, i < m → m ≤ K → towerStepChart S Y m ∈ ball 0 r) :
    towerStepUnits S (expField Y) i = expField (towerStepChart S Y i) := by
  revert hY
  induction hi using Nat.decreasingInduction with
  | self =>
    intro _
    rw [towerStepUnits_self, towerStepChart_self]
  | of_succ i hiK ih =>
    intro hY
    have hM : M₀ ≤ towerSize L N i := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i))
    rw [towerStepUnits_of_lt S _ hiK, ih fun m hm hmK ↦ hY m (by omega) hmK,
      towerStepChart_of_lt S Y hiK]
    exact hS.apply_expField hM (hY (i + 1) (Nat.lt_succ_self i) hiK)

/-- **The chart of the composite is the logarithmic composite** (CMP 98 (121), (127)), at the flat
background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T2′): for
`i < K`, if `M₀ ≤ N` and every level `m ∈ (i + 1, K]` is in the ball of radius `r`, then
`-i log towerStepUnits S (exp (i Y)) i = towerStepChart S Y i`. -/
theorem towerStepUnits_chart_eq (hS : IsStepChart L M₀ S r B) {N K : ℕ} [NeZero N]
    (hN : M₀ ≤ N) (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {i : ℕ} (hi : i < K)
    (hY : ∀ m, i + 1 < m → m ≤ K → towerStepChart S Y m ∈ ball 0 r) :
    (fun c ↦ -(I • localLog ℂ A (towerStepUnits S (expField Y) i c : A))) =
      towerStepChart S Y i := by
  rw [towerStepUnits_of_lt S _ hi,
    hS.towerStepUnits_expField_eq hN Y (i := i + 1) (Nat.succ_le_of_lt hi) hY,
    towerStepChart_of_lt S Y hi]
  rfl

/-- **T2-1 at the flat background** (CMP 98 (130)–(131) at `U₀ = 1`, uniformly in the depth):
let `M₀ ≤ N`, `j ≤ K`, `‖Y‖ ≤ e`, `8 (8 B / r²) L^{K-j} e ≤ L²` and `2 L^{K-j-1} e ≤ r / 4`. Then
every level `m ∈ [j, K]` of the logarithmic composite has
`L² ‖a_m‖ ≤ L² L^{K-m} e + 8 (8 B / r²) L^{2(K-m)} e²` and `‖a_m‖ ≤ 2 L^{K-m} e`; in particular
every level `m ∈ (j, K]` is in the ball `r / 4` of (s1). Proof: decreasing induction with the
one-level lemma `norm_apply_le_of_lineSumKernelBound` at `ε = 0`
(`‖T a‖ ≤ L ‖a‖ + (8 B / r²) ‖a‖²`), and `8 L + 4 L² ≤ 8 L²` for `L ≥ 2`. -/
theorem norm_towerStepChart_le (hS : IsStepChart L M₀ S r B) (hL : 2 ≤ L) {N K : ℕ} [NeZero N]
    (hN : M₀ ≤ N) {j : ℕ} {Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {e : ℝ}
    (hY : ‖Y‖ ≤ e) (h1 : 8 * (8 * B / r ^ 2) * (L : ℝ) ^ (K - j) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (L : ℝ) ^ (K - j - 1) * e ≤ r / 4) {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) :
    (L : ℝ) ^ 2 * ‖towerStepChart S Y m‖ ≤
        (L : ℝ) ^ 2 * (L : ℝ) ^ (K - m) * e +
          8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - m)) ^ 2 * e ^ 2 ∧
      ‖towerStepChart S Y m‖ ≤ 2 * (L : ℝ) ^ (K - m) * e := by
  have hr := hS.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.norm_le N hN)
  set K₂ := 8 * B / r ^ 2 with hK₂def
  have hK₂ : 0 ≤ K₂ := div_nonneg (by linarith) (by positivity)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have he0 : 0 ≤ e := (norm_nonneg _).trans hY
  have hsecond (p : ℕ) (hp : p ≤ K - j) (y : ℝ)
      (hy : (L : ℝ) ^ 2 * y ≤ (L : ℝ) ^ 2 * (L : ℝ) ^ p * e + 8 * K₂ * ((L : ℝ) ^ p) ^ 2 * e ^ 2) :
      y ≤ 2 * (L : ℝ) ^ p * e := by
    have hpow : (L : ℝ) ^ p ≤ (L : ℝ) ^ (K - j) := pow_le_pow_right₀ hL1 hp
    have hp0 : 0 ≤ (L : ℝ) ^ p := by positivity
    have h8 : 8 * K₂ * (L : ℝ) ^ p * e ≤ (L : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow he0)
        (by linarith : (0 : ℝ) ≤ 8 * K₂)
      linarith
    have h9 : 8 * K₂ * ((L : ℝ) ^ p) ^ 2 * e ^ 2 ≤ (L : ℝ) ^ 2 * (L : ℝ) ^ p * e := by
      have := mul_le_mul_of_nonneg_right h8 (mul_nonneg hp0 he0)
      linarith
    have hL2' : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    exact le_of_mul_le_mul_left (by linarith : (L : ℝ) ^ 2 * y ≤ (L : ℝ) ^ 2 * (2 * L ^ p * e))
      hL2'
  have hfirst : ∀ m, j ≤ m → m ≤ K → (L : ℝ) ^ 2 * ‖towerStepChart S Y m‖ ≤
      (L : ℝ) ^ 2 * (L : ℝ) ^ (K - m) * e + 8 * K₂ * ((L : ℝ) ^ (K - m)) ^ 2 * e ^ 2 := by
    intro m hjm hmK
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _
      rw [towerStepChart_self]
      simp only [Nat.sub_self, pow_zero, one_pow, mul_one]
      nlinarith [mul_le_mul_of_nonneg_left hY (sq_nonneg (L : ℝ)), mul_nonneg hK₂ (sq_nonneg e)]
    | of_succ m hmK ih =>
      intro hjm
      have ih' := ih (by omega)
      set q := (L : ℝ) ^ (K - (m + 1)) with hq
      have hq0 : 0 ≤ q := by positivity
      have hx2 : ‖towerStepChart S Y (m + 1)‖ ≤ 2 * q * e := hsecond _ (by omega) _ ih'
      have hqr : 2 * q * e ≤ r / 4 := by
        have hpow : q ≤ (L : ℝ) ^ (K - j - 1) := pow_le_pow_right₀ hL1 (by omega)
        nlinarith [mul_le_mul_of_nonneg_right hpow he0]
      have hM : M₀ ≤ towerSize L N m := hN.trans (by
        rw [towerSize_eq]
        exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
      have hstep := norm_apply_le_of_lineSumKernelBound (T := stepChart S (towerSize L N m)) hr
        (hS.analyticOnNhd _ hM) (hS.norm_le _ hM) (hS.map_zero _ hM) le_rfl
        (hS.norm_fderiv_zero_apply_le hM) hx2 hqr
      rw [mul_zero, add_zero, ← hK₂def] at hstep
      have hstep' : ‖stepChart S (towerSize L N m) (towerStepChart S Y (m + 1))‖ ≤
          L * ‖towerStepChart S Y (m + 1)‖ + K₂ * (2 * q * e) ^ 2 := hstep
      have hKm : (L : ℝ) ^ (K - m) = q * L := by
        rw [hq, ← pow_succ]
        congr 1
        omega
      rw [towerStepChart_of_lt S Y hmK, hKm]
      have hA := mul_le_mul_of_nonneg_left hstep' (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 2)
      have hB' := mul_le_mul_of_nonneg_left ih' hL0.le
      have hC : 0 ≤ K₂ * q ^ 2 * e ^ 2 :=
        mul_nonneg (mul_nonneg hK₂ (sq_nonneg q)) (sq_nonneg e)
      have hD : (8 * (L : ℝ) + 4 * (L : ℝ) ^ 2) * (K₂ * q ^ 2 * e ^ 2) ≤
          8 * (L : ℝ) ^ 2 * (K₂ * q ^ 2 * e ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hC
      nlinarith [hA, hB', hD]
  exact ⟨hfirst m hjm hmK, hsecond _ (by omega) _ (hfirst m hjm hmK)⟩

end IsStepChart

/-! ### The cut field is small (T2-0b) -/

section Cut

variable {L : ℕ} [NeZero L]

/-- **T2-0b: the cone of a retained row lies in the next domain** (CMP 99a (1.12)–(1.13), CMP
102b (152); as in `exists_cut_towerNewCoordC_domain`): for a domain sequence with separation
`(d (d + 3) + 2) L ≤ ϱ`, a link `c` of level `j ≤ K` with an end point in `Λ_{K-j}` and a fine
site `x` whose site of level `j` is `c₋` or `c₊`, the spacing of `x` is at most
`L · L^{-(K-j)}`. -/
theorem layerScale_inv_le_of_mem_cone {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ) {j : ℕ} (hj : j ≤ K)
    {c : LatticeLink (ι → ZMod (towerSize L N j)) ι}
    (hc : c.site ∈ levelSites L N K Ω j ∨ c.target (Pi.single · 1) ∈ levelSites L N K Ω j)
    {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K j x = c.site ∨ towerIndex L N K j x = c.site + Pi.single c.dir 1) :
    (Multiscale.layerScale L K Ω x)⁻¹ ≤ L * levelSpacing L (K - j) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  rcases hj.lt_or_eq with hj' | rfl
  swap
  · rw [Nat.sub_self, levelSpacing, pow_zero, inv_one, mul_one]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hL1)).trans hL1
  obtain ⟨z, hz, hcz⟩ : ∃ z ∈ levelSites L N K Ω j, torusDist c.site z ≤ 1 := by
    rcases hc with h | h
    · exact ⟨c.site, h, by rw [torusDist_self]; norm_num⟩
    · exact ⟨_, h, torusDist_add_single_le c.site c.dir⟩
  set y₀ := levelEmbedN L N K j c.site with hy₀def
  have hy₀ : towerIndex L N K j y₀ = c.site := towerIndex_levelEmbedN hj c.site
  have hp : (1 : ℝ) ≤ (L : ℝ) ^ (K - j) := one_le_pow₀ hL1
  have hyz : torusDist y₀ (levelEmbedN L N K j z) ≤ (L : ℝ) ^ (K - j) :=
    (torusDist_levelEmbedN_le hj c.site z).trans
      (mul_le_of_le_one_right (by positivity) hcz)
  have hdx : torusDist x y₀ ≤ (Fintype.card ι + 1) * (L : ℝ) ^ (K - j) - Fintype.card ι :=
    torusDist_le_of_towerIndex_eq_or hj c hy₀ hx
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hxΩ : x ∈ Ω (K - j - 1) := by
    refine mem_domain_of_torusDist_levelEmbedN_le hΩ hj' hz hϱ ?_
    have t := torusDist_triangle x y₀ (levelEmbedN L N K j z)
    nlinarith [mul_nonneg hd0 (zero_le_one.trans hp), mul_nonneg (mul_nonneg hd0 hd0)
      (zero_le_one.trans hp)]
  have h := levelSpacing_layer_le hΩ (by omega : K - j - 1 ≤ K) hxΩ
  have e : levelSpacing L (K - j - 1) = L * levelSpacing L (K - j) := by
    rw [levelSpacing_eq_mul_succ (K - j - 1), show K - j - 1 + 1 = K - j by omega]
  exact h.trans e.le

/-- **T2-0b: the cut field is small at every link** (CMP 102b (152), the layered norm of (43)):
under the hypotheses of `layerScale_inv_le_of_mem_cone`, a field `z` of the layered space has
`‖z l‖ ≤ ‖z‖ · L · L^{-(K-j)}` at every fine link `l` of the cone of `c`. -/
theorem norm_toFun_le_of_mem_cone {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ) {j : ℕ} (hj : j ≤ K)
    {c : LatticeLink (ι → ZMod (towerSize L N j)) ι}
    (hc : c.site ∈ levelSites L N K Ω j ∨ c.target (Pi.single · 1) ∈ levelSites L N K Ω j)
    (z : ScaledSup (layerCurlScaling A L K N Ω)) {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : towerIndex L N K j l.site = c.site ∨
      towerIndex L N K j l.site = c.site + Pi.single c.dir 1) :
    ‖ScaledSup.toFun z l‖ ≤ ‖z‖ * (L * levelSpacing L (K - j)) :=
  (((CurlNorm.norm_le_iff (norm_nonneg z)).1 le_rfl).1 l).trans
    (mul_le_mul_of_nonneg_left (layerScale_inv_le_of_mem_cone hΩ hϱ hj hc hl) (norm_nonneg z))

end Cut

end LatticeGauge
