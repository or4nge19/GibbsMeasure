/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchWeak

/-!
# The line terms of a patch in its local gauge: the box condition and the per-patch bounds

The covariant model of the averages, weaker than T. Bałaban, CMP 99 (1985), 389 in the object (the
print's `Q_j(U)`, `Q'_j(U)` are those of the chain of averaging operations); the slice `hP` at `U`
is not yet proved. The local field of an admissible patch `(j, c)` is the flat one of `g v` in the
patch gauge `g`, whose links on the cube `nearBase + [0, 4 L^j)^d` are within
`η = 4 d L² κ₀ / L^j` of `1`. Its error carries the flat line terms of `g v` on the bonds read by
`lineBound` and `patchFineBound`. This file compares them with the covariant ones:

* `val_sub_nearBase_le_of_isNearBlock`, `val_sub_nearBase_add_le_of_subCorner`: the box condition
  `offset + 2 L^i ≤ 4 L^j` of `norm_blockTransport_mul_lineTransport_sub_one_le_of_box` for the near
  corners of level `j` and for the bonds of level `j - 1` of the descent and of the fine sums
  (tight along the bond);
* `levelLineTerm_gaugeField_le_of_box`, `levelLineTerm_gaugeField_le_of_isAdmissiblePatch`: on such
  a bond, `levelLineTerm (g v) ≤ 2 [bond] W_i ‖Q_i(U) v‖² + 2 ε₀² [bond] (L^i)⁻³ ∑_{lines} ‖v‖²`,
  `ε₀ = 4 d (d + 1) L² κ₀`;
* `lineBound_le_of_le`, `levelBondWeight_mul_nearLine_le_of_le`, `inv_sq_mul_patchFine_le_of_le`:
  the line terms `W_j nearLine A c` and `L^{-2j} patchFine A j c` of an admissible patch are
  bounded by the near-block sums of ANY bond term `G ≥ 0` that bounds `levelLineTerm A` on the bonds
  of the box (the flat `levelBondWeight_mul_norm_sq_le_lineBound`,
  `levelBondWeight_mul_patchFineLine_le`).

Every constant depends on `d` and `L` only. The hypothesis on the background of the consumers has
the compiled non-flat instance `exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`
(a central `U(1)` background).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-! ### The box condition near a patch -/

omit [Fintype ι] [LinearOrder ι] in
/-- **The near corners of a patch are at offsets at most `2 L^j`** from its base `c - L^j 𝟙`: a
corner `c₀` of level `j` near the corner `c` has `(c₀ ν - nearBase ν).val ≤ 2 L^j` (a multiple of
`L^j` below `3 L^j`). -/
theorem val_sub_nearBase_le_of_isNearBlock (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) {j : ℕ} (hj : j ≤ k) {c c₀ : ι → ZMod n} (hc : blockCorner L j c = c)
    (hc₀ : blockCorner L j c₀ = c₀) (hn : IsNearBlock L j c c₀) (ν : ι) :
    (c₀ ν - nearBase L j c ν).val ≤ 2 * L ^ j := by
  have hL : 0 < L := hgeom.one_le
  have hb := pow_pos hL j
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hj).trans hgeom.pow_dvd
  have h0 : (c₀ ν - nearBase L j c ν).val < 3 * L ^ j :=
    val_sub_nearBase_lt_of_isNearBlock hgeom h3 hj hc (by rwa [hc₀]) ν
  have hd : L ^ j ∣ (c₀ ν - nearBase L j c ν).val := by
    rw [sub_eq_add_neg]
    exact dvd_val_add hLn (dvd_val_of_lineCorner_eq (congrFun hc₀ ν))
      (dvd_val_neg hLn (dvd_val_nearBase hLn hc ν))
  obtain ⟨q, hq⟩ := hd
  rw [hq] at h0 ⊢
  have : q < 3 := by
    by_contra h
    push Not at h
    nlinarith
  nlinarith

omit [Fintype ι] in
/-- **The bonds of the level below near a patch lie in its box**: for a near corner `c₀` of level
`i + 1`, a sub-corner `y'` of level `i` of its block and `s < L`, the corner `y' + s L^i e_μ` has
`(y ν - nearBase ν).val + 2 L^i ≤ 4 L^{i + 1}` in every direction (with equality possible along
`μ`): the box condition of the descent bonds of `lineBound` and, at `s = 0`, of the fine bonds of
`patchFineBound`. -/
theorem val_sub_nearBase_add_le_of_subCorner (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) {i : ℕ} (hi : i + 1 ≤ k) {c c₀ y' : ι → ZMod n}
    (hc : blockCorner L (i + 1) c = c) (hc₀ : blockCorner L (i + 1) c₀ = c₀)
    (hn : IsNearBlock L (i + 1) c c₀) (hy' : blockCorner L i y' = y')
    (hy'c : blockCorner L (i + 1) y' = c₀) {s : ℕ} (hs : s < L) (μ ν : ι) :
    ((y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) ν - nearBase L (i + 1) c ν).val +
      2 * L ^ i ≤ 4 * L ^ (i + 1) := by
  have hL : 0 < L := hgeom.one_le
  have hLni : L ^ i ∣ n := (pow_dvd_pow L (by omega)).trans hgeom.pow_dvd
  have hP : L ^ (i + 1) = L ^ i * L := pow_succ L i
  -- the sub-corner against the corner: a multiple of `L^i` below `L^{i + 1}`
  have h1 : (y' ν - c₀ ν).val + L ^ i ≤ L ^ (i + 1) := by
    have hlt : (y' ν - c₀ ν).val < L ^ (i + 1) := by
      have := val_sub_blockCorner_lt hL (i + 1) y' ν
      rwa [hy'c] at this
    have hc₀d : L ^ (i + 1) ∣ (c₀ ν).val := dvd_val_of_lineCorner_eq (congrFun hc₀ ν)
    have hd : L ^ i ∣ (y' ν - c₀ ν).val := by
      rw [sub_eq_add_neg]
      exact dvd_val_add hLni (dvd_val_of_lineCorner_eq (congrFun hy' ν))
        (dvd_val_neg hLni ((pow_dvd_pow L (Nat.le_succ i)).trans hc₀d))
    obtain ⟨q, hq⟩ := hd
    rw [hq, hP] at hlt
    rw [hq, hP]
    have hqL : q < L := Nat.lt_of_mul_lt_mul_left hlt
    calc L ^ i * q + L ^ i = L ^ i * (q + 1) := by ring
      _ ≤ L ^ i * L := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hqL)
  -- the shift along `μ`
  have h2 : (((s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) ν).val + L ^ i ≤ L ^ (i + 1) := by
    have hsL : s * L ^ i + L ^ i ≤ L ^ (i + 1) := by
      rw [hP]
      calc s * L ^ i + L ^ i = L ^ i * (s + 1) := by ring
        _ ≤ L ^ i * L := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hs)
    rw [Pi.smul_apply]
    by_cases hνμ : ν = μ
    · subst hνμ
      rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.val_natCast]
      exact (Nat.add_le_add_right (Nat.mod_le _ _) _).trans hsL
    · rw [Pi.single_eq_of_ne hνμ, smul_zero, ZMod.val_zero, zero_add]
      exact Nat.pow_le_pow_right hL (Nat.le_succ i)
  -- the corner against the base
  have h3' := val_sub_nearBase_le_of_isNearBlock hgeom h3 hi hc hc₀ hn ν
  have hsplit : (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) ν - nearBase L (i + 1) c ν =
      (y' ν - c₀ ν) + ((((s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) ν) +
        (c₀ ν - nearBase L (i + 1) c ν)) := by
    rw [Pi.add_apply]
    ring
  rw [hsplit]
  have hle := (ZMod.val_add_le (y' ν - c₀ ν) _).trans
    (Nat.add_le_add_left (ZMod.val_add_le (((s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) ν)
      (c₀ ν - nearBase L (i + 1) c ν)) _)
  omega

/-! ### The per-patch line terms for an abstract bond term -/

/-- **The bound of a near bond by an abstract bond term**: if `G` bounds the line terms of `A` on
the bonds of levels `≤ j` in the box of the patch `(j, c)`, then for a near corner `c₀` of level
`j`, `lineBound A j c₀ μ ≤ G j c₀ μ +
[1 ≤ j] L⁻³ ∑_{s < L} ∑_{y'} G (j - 1) (y' + s L^{j - 1} e_μ) μ`. -/
theorem lineBound_le_of_le (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n) {j : ℕ}
    (hj : j ≤ k) {c c₀ : ι → ZMod n} (hc : blockCorner L j c = c)
    (hc₀ : blockCorner L j c₀ = c₀) (hn : IsNearBlock L j c c₀) {E : Type*}
    [NormedAddCommGroup E] (A : ι → (ι → ZMod n) → E) (G : ℕ → (ι → ZMod n) → ι → ℝ)
    (hG : ∀ i, i ≤ j → ∀ y μ, (∀ ν, (y ν - nearBase L j c ν).val + 2 * L ^ i ≤ 4 * L ^ j) →
      levelLineTerm L k Ω A i y μ ≤ G i y μ) (μ : ι) :
    lineBound L k Ω A j c₀ μ ≤ G j c₀ μ + (if 1 ≤ j then ((L : ℝ) ^ 3)⁻¹ *
      ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
        blockCorner L (j - 1) y' = y' ∧ blockCorner L j y' = c₀),
        G (j - 1) (y' + (s * L ^ (j - 1)) • (Pi.single μ 1 : ι → ZMod n)) μ else 0) := by
  have h0 : levelLineTerm L k Ω A j c₀ μ ≤ G j c₀ μ := hG j le_rfl c₀ μ fun ν ↦ by
    have := val_sub_nearBase_le_of_isNearBlock hgeom h3 hj hc hc₀ hn ν
    omega
  rcases j with _ | i
  · rw [lineBound, ite_eq_right (show ¬ (1 ≤ 0) by omega), add_zero]
    exact h0
  · rw [lineBound, ite_eq_left (show 1 ≤ i + 1 by omega)]
    simp only [add_tsub_cancel_right]
    refine add_le_add h0 (mul_le_mul_of_nonneg_left (sum_le_sum fun s hs ↦ sum_le_sum
      fun y' hy' ↦ hG i (Nat.le_succ i) _ μ fun ν ↦ val_sub_nearBase_add_le_of_subCorner hgeom h3
        hj hc hc₀ hn (mem_filter.1 hy').2.1 (mem_filter.1 hy').2.2 (mem_range.1 hs) μ ν) ?_)
    positivity

/-- **The line energy of an admissible patch for an abstract bond term**: if `G` bounds the line
terms of `A` on the bonds of levels `≤ j` in the box of the admissible patch `(j, c)`, then
`W_j nearLine A c ≤ ∑_{near c₀} ∑_μ (G j c₀ μ + [1 ≤ j] L⁻³ ∑_{s < L} ∑_{y'}
G (j - 1) (y' + s L^{j - 1} e_μ) μ)` (`levelBondWeight_mul_norm_sq_le_lineBound`). -/
theorem levelBondWeight_mul_nearLine_le_of_le (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) {j : ℕ} (hj : j ≤ k) {c : ι → ZMod n} (hc : blockCorner L j c = c)
    (hadm : IsAdmissiblePatch L k Ω j c) {E : Type*} [NormedAddCommGroup E]
    (A : ι → (ι → ZMod n) → E) (G : ℕ → (ι → ZMod n) → ι → ℝ)
    (hG : ∀ i, i ≤ j → ∀ y μ, (∀ ν, (y ν - nearBase L j c ν).val + 2 * L ^ i ≤ 4 * L ^ j) →
      levelLineTerm L k Ω A i y μ ≤ G i y μ) :
    levelBondWeight (Fintype.card ι) L j 1 * nearLine L j A c ≤
      ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
        (if IsNearBlock L j c c₀ then ∑ μ, (G j c₀ μ + (if 1 ≤ j then ((L : ℝ) ^ 3)⁻¹ *
          ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
            blockCorner L (j - 1) y' = y' ∧ blockCorner L j y' = c₀),
            G (j - 1) (y' + (s * L ^ (j - 1)) • (Pi.single μ 1 : ι → ZMod n)) μ else 0))
          else 0) := by
  have e : levelBondWeight (Fintype.card ι) L j 1 * nearLine L j A c =
      ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀), ∑ μ,
        (if IsNearBlock L j c c₀ then
          levelBondWeight (Fintype.card ι) L j 1 * ‖blockLineSum L j A μ c₀‖ ^ 2 else 0) := by
    rw [nearLine, mul_sum, sum_comm]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun c₀ _ ↦ by rw [mul_ite, mul_zero]
  rw [e]
  refine sum_le_sum fun c₀ hc₀ ↦ ?_
  have hc₀' : blockCorner L j c₀ = c₀ := (mem_filter.1 hc₀).2
  by_cases hn : IsNearBlock L j c c₀
  · rw [ite_eq_left hn]
    refine sum_le_sum fun μ _ ↦ ?_
    rw [ite_eq_left hn]
    exact (levelBondWeight_mul_norm_sq_le_lineBound hgeom h3 hj hc hadm hc₀' hn A μ).trans
      (lineBound_le_of_le hgeom h3 hj hc hc₀' hn A G hG μ)
  · rw [ite_eq_right hn]
    exact (sum_eq_zero fun μ _ ↦ ite_eq_right hn).le

/-- **The fine term of an admissible patch for an abstract bond term**: if `G` bounds the line terms
of `A` on the bonds of levels `≤ j` in the box of the admissible patch `(j, c)`, then
`L^{-2j} patchFine A j c ≤ ∑_{near c₀} [1 ≤ j] ∑_μ ∑_{c'} G (j - 1) c' μ`, `c'` the sub-corners of
level `j - 1` of `c₀` (`levelBondWeight_mul_patchFineLine_le`). -/
theorem inv_sq_mul_patchFine_le_of_le (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n)
    {j : ℕ} (hj : j ≤ k) {c : ι → ZMod n} (hc : blockCorner L j c = c)
    (hadm : IsAdmissiblePatch L k Ω j c) {E : Type*} [NormedAddCommGroup E]
    (A : ι → (ι → ZMod n) → E) (G : ℕ → (ι → ZMod n) → ι → ℝ)
    (hG : ∀ i, i ≤ j → ∀ y μ, (∀ ν, (y ν - nearBase L j c ν).val + 2 * L ^ i ≤ 4 * L ^ j) →
      levelLineTerm L k Ω A i y μ ≤ G i y μ) :
    (((L ^ j : ℕ) : ℝ) ^ 2)⁻¹ * patchFine L Ω A j c ≤
      ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
        (if IsNearBlock L j c c₀ then (if 1 ≤ j then ∑ μ, ∑ c' ∈ univ.filter
          (fun c' : ι → ZMod n ↦ blockCorner L (j - 1) c' = c' ∧ blockCorner L j c' = c₀),
            G (j - 1) c' μ else 0) else 0) := by
  have hL : 0 < L := hgeom.one_le
  rcases j with _ | i
  · simp only [patchFine, mul_zero]
    exact sum_nonneg fun c₀ _ ↦ by rw [ite_eq_right (show ¬ (1 ≤ 0) by omega), ite_self]
  · have hfine := levelBondWeight_mul_patchFineLine_le hgeom h3 hj hc hadm A
    have hw : 0 ≤ levelBondWeight (Fintype.card ι) L i 1 * patchFineLine L Ω A i c :=
      mul_nonneg (by unfold levelBondWeight; positivity) (patchFineLine_nonneg _ _ _)
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hinv : ((L : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
    have e : (((L ^ (i + 1) : ℕ) : ℝ) ^ 2)⁻¹ * patchFine L Ω A (i + 1) c =
        ((L : ℝ) ^ 2)⁻¹ * (levelBondWeight (Fintype.card ι) L i 1 *
          patchFineLine L Ω A i c) := by
      have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
      simp only [patchFine, levelBondWeight]
      rw [Nat.cast_pow, Nat.cast_pow, pow_succ (L : ℝ) i]
      field_simp
      ring
    rw [e]
    refine ((mul_le_of_le_one_left hw hinv).trans hfine).trans ?_
    refine sum_le_sum fun c₀ hc₀ ↦ ?_
    have hc₀' : blockCorner L (i + 1) c₀ = c₀ := (mem_filter.1 hc₀).2
    by_cases hn : IsNearBlock L (i + 1) c c₀
    · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left (show 1 ≤ i + 1 by omega)]
      simp only [add_tsub_cancel_right]
      refine sum_le_sum fun μ _ ↦ sum_le_sum fun c' hc' ↦ hG i (Nat.le_succ i) c' μ fun ν ↦ ?_
      have h := val_sub_nearBase_add_le_of_subCorner hgeom h3 hj hc hc₀' hn
        (mem_filter.1 hc').2.1 (mem_filter.1 hc').2.2 hL μ ν
      have e0 : c' + (0 * L ^ i) • (Pi.single μ 1 : ι → ZMod n) = c' := by simp
      rwa [e0] at h
    · rw [ite_eq_right hn, ite_eq_right hn]

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The line terms of the local field against the covariant terms -/

/-- **A line term of the local field against the covariant terms, in a box** (the covariant model
of the averages, weaker than CMP 99 (3.16) in the object): if the links of `U^g` in the box
`b + [0, R)^d` (`R ≤ n`) are within `η` of `1` and the corner `y` of a bond of level `i` has
`(y ν - b ν).val + 2 L^i ≤ R`, then `levelLineTerm (g v) i y μ ≤ 2 [bond] W_i ‖Q_i(U) v (y, μ)‖² +
2 ((d + 1) L^i η)² [bond] (L^i)⁻³ ∑_{x ∈ B_i(y)} ∑_{t < L^i} ‖v(x + t e_μ)‖²`, `[bond]` the
indicator of `IsLevelBond univ`. -/
theorem levelLineTerm_gaugeField_le_of_box {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {i : ℕ} (hL : 0 < L) (hLn : L ^ i ∣ n)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)} {η : ℝ} (hη : 0 ≤ η) {b : ι → ZMod n} {R : ℕ}
    (hRn : R ≤ n)
    (hV : ∀ (z : ι → ZMod n) (μ : ι), (∀ ν, (z ν - b ν).val < R) → (z μ - b μ).val + 1 < R →
      ‖((gaugeLink g U ⟨z, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η)
    (A : ((ι → ZMod n) × ι) × κ → ℂ) {y : ι → ZMod n}
    (hy : ∀ ν, (y ν - b ν).val + 2 * L ^ i ≤ R) (μ : ι) :
    levelLineTerm L k Ω (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField A (x, μ))) i y μ ≤
      2 * (if IsLevelBond univ L k Ω i y μ then
        levelBondWeight (Fintype.card ι) L i 1 * ‖levelLineSum o L i U A y μ‖ ^ 2 else 0) +
      2 * ((Fintype.card ι + 1) * (L : ℝ) ^ i * η) ^ 2 *
        (if IsLevelBond univ L k Ω i y μ then (((L : ℝ) ^ i) ^ 3)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
            ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ ^ 2 else 0) := by
  unfold levelLineTerm
  split_ifs with hb
  · have hε : ∀ x, blockCorner L i x = y → ∀ t < L ^ i,
        ‖((blockTransport o L i (gaugeLink g U) x * lineTransport (gaugeLink g U) x μ t :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ (Fintype.card ι + 1) * (L : ℝ) ^ i * η :=
      fun x hx t ht ↦ norm_blockTransport_mul_lineTransport_sub_one_le_of_box hL ho hη hRn hV
        (fun ν ↦ by rw [hx]; exact hy ν) μ ht
    refine (levelBondWeight_mul_norm_blockLineSum_gaugeField_sq_le ho ho' hL hLn A hb.1 μ
      hε).trans (le_of_eq ?_)
    ring
  · simp

/-- **A line term of the local field of an admissible patch against the covariant terms** (the
covariant model of the averages, weaker than CMP 99 (3.16) in the object): in the patch gauge `g`
of `exists_gauge_and_layerTransport_patchField_le_of_isAdmissiblePatch` (the links of the cube of
the patch `(j, c)` within `η = 4 d L² κ₀ / L^j` of `1`, `4 L^k ≤ n`), every bond of level `i ≤ j`
in the box of the patch has `levelLineTerm (g v) i y μ ≤ 2 [bond] W_i ‖Q_i(U) v (y, μ)‖² +
2 ε₀² [bond] (L^i)⁻³ ∑_{x ∈ B_i(y)} ∑_{t < L^i} ‖v(x + t e_μ)‖²`, `ε₀ = 4 d (d + 1) L² κ₀`
(`(d + 1) L^i η ≤ ε₀`). The hypothesis on the background of the consumers has the compiled
non-flat instance `exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem levelLineTerm_gaugeField_le_of_isAdmissiblePatch {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {j : ℕ}
    (hj : j ≤ k) {c : ι → ZMod n} {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hg : ∀ (x : ι → ZMod n) (μ : ι), (∀ ν, (x ν - nearBase L j c ν).val < 4 * L ^ j) →
      (x μ - nearBase L j c μ).val + 1 < 4 * L ^ j →
        ‖((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j)
    (A : ((ι → ZMod n) × ι) × κ → ℂ) {i : ℕ} (hi : i ≤ j) (y : ι → ZMod n) (μ : ι)
    (hy : ∀ ν, (y ν - nearBase L j c ν).val + 2 * L ^ i ≤ 4 * L ^ j) :
    levelLineTerm L k Ω (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField A (x, μ))) i y μ ≤
      2 * (if IsLevelBond univ L k Ω i y μ then
        levelBondWeight (Fintype.card ι) L i 1 * ‖levelLineSum o L i U A y μ‖ ^ 2 else 0) +
      2 * (4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀) ^ 2 *
        (if IsLevelBond univ L k Ω i y μ then (((L : ℝ) ^ i) ^ 3)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
            ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ ^ 2 else 0) := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLn : L ^ i ∣ n := (pow_dvd_pow L (hi.trans hj)).trans hgeom.pow_dvd
  have hRn : 4 * L ^ j ≤ n := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hL hj)).trans h4
  have hη : 0 ≤ 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j :=
    div_nonneg (mul_nonneg (by positivity) hκ₀) (by positivity)
  have h := levelLineTerm_gaugeField_le_of_box (k := k) (Ω := Ω) ho ho' hL hLn hη hRn hg A hy μ
  have hε0 : 0 ≤ (Fintype.card ι + 1) * (L : ℝ) ^ i *
      (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j) :=
    mul_nonneg (by positivity) hη
  have hε₀ : 0 ≤ 4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀ :=
    mul_nonneg (by positivity) hκ₀
  have hq : (L : ℝ) ^ i / (L : ℝ) ^ j ≤ 1 :=
    div_le_one_of_le₀ (pow_le_pow_right₀ hL1 hi) (by positivity)
  have hle : (Fintype.card ι + 1) * (L : ℝ) ^ i *
      (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j) ≤
      4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀ := by
    have e : (Fintype.card ι + 1) * (L : ℝ) ^ i *
        (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j) =
        4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀ *
          ((L : ℝ) ^ i / (L : ℝ) ^ j) := by ring
    rw [e]
    exact mul_le_of_le_one_right hε₀ hq
  have hsq := pow_le_pow_left₀ hε0 hle 2
  have hT : 0 ≤ (if IsLevelBond univ L k Ω i y μ then (((L : ℝ) ^ i) ^ 3)⁻¹ *
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
        ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ ^ 2 else 0) := by
    positivity
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (by norm_num)) hT))

end LatticeGauge.Multiscale
