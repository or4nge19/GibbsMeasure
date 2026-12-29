/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Runs driven by a prefix coefficient: flow bound, first passage, common label interval

The arithmetic of the canonical coupling sequence of YM3_main §`sec:first-passage`
(ethanwsussman/Yang--Mills-LLM-experiment, `YM3/YM3_main.tex` at `5d883a6`, L63700–63900):
`x₀ = β`, `b_{j+1} = 𝖼𝖿(Ê^{(j+1)}[x₀, …, x_j])`, `x_{j+1} = L⁻¹ x_j - b_{j+1}` (III-5-15). This
file owns the run of an arbitrary coefficient map `e j : ℝ^{j+1} → ℝ` read on the prefix
(`prefixRun`, through its prefixes `runPrefix`), and the first-passage data at a threshold `X`
(`firstPassageData`): the pairs `(K, β)`, `K ≥ 1`, with `K` the least index of `x_j(β) ≤ X`.
YM3_main's run is the instance `e j = 𝖼𝖿 ∘ Ê^{(j+1)}` (the coefficient of the regular family of
Proposition II-144-26), which is not built here: the theorems below read only the bound
`|e j p| ≤ B` on prefixes `p ≥ T` (II-144-26, (eq:real-progression-coefficient): `|e_j| ≤ B♯`;
the prefixes at least `T`, YM3_main `γ⁻² ≥ T`).

* `abs_prefixRun_sub_le`: the flow bound `|x_j - L^{-(j-i)} x_i| ≤ B̄ (1 - L^{-(j-i)})`,
  `B̄ = L B / (L - 1)` (II-132-36, III-5-13), while the run stays at least `T`.
* `existsUnique_mem_firstPassageData`: for `β > X` there is exactly one first-passage datum
  `(K, β)` (Proposition III-5-11, existence and uniqueness; Corollary III-5-19, the sets
  `𝒲_K = {β : (K, β) first passage}` are disjoint with union `(X, ∞)`).
* `prefixRun_mem_window_of_mem_firstPassageData`: at `X = L (c + B)` (`c = g⁻²`,
  `X_g = L (g⁻² + B♯)`, III-1-5), `c < x_K ≤ X < x_j` for `j < K` (III-5-12) and the label bounds
  `c + B (L - 2)/(L - 1) < L^{-K} β ≤ L (c + B̄) - B̄ L^{-K}` (III-5-14).
* `mk_mem_firstPassageData_of_mem_Ioc`: every `b ∈ I(g) = (c + B̄, X - B̄]` gives the
  first-passage datum `(K, L^K b)` for every `K ≥ 1` (Corollary III-5-19, (III-5-20) left).

Searched: lgt `Renormalization/CouplingFlow.lean` (runs `x (l + 1) = x l - β (l + 1)` without the
factor `L⁻¹` and with given increments), `Renormalization/LastScale.lean`, the GibbsMeasure carrier
(`BalabanRepresentation`) and pinned Mathlib: no run driven by a prefix coefficient.

Home: moved unchanged (names, statements, proofs) from lgt `EuclideanQFT/Renormalization/
FirstPassage.lean` (SPEC-YM r11, lgt `11d43d6e`) into the carrier, next to `AdmissiblePrefix`, so
that the carrier's canonical run of YM3 (`RegularCoefficient.lean`) is `prefixRun` of the carrier's
constructed coefficient; the carrier cannot import lgt. The file imports Mathlib only.
-/

@[expose] public section

noncomputable section

open Filter

namespace Renormalization

/-- **The prefixes `(x₀, …, x_j)` of the run** `x₀ = β`, `x_{j+1} = L⁻¹ x_j - e_j(x₀, …, x_j)`
(YM3_main (III-5-15) with the coefficient map `e`). -/
def runPrefix (L : ℝ) (e : (j : ℕ) → (Fin (j + 1) → ℝ) → ℝ) (β : ℝ) :
    (j : ℕ) → Fin (j + 1) → ℝ
  | 0 => fun _ ↦ β
  | j + 1 => Fin.snoc (α := fun _ ↦ ℝ) (runPrefix L e β j)
      (L⁻¹ * runPrefix L e β j (Fin.last j) - e j (runPrefix L e β j))

/-- **The run of a prefix coefficient** `x_j = x_j(β)`: `x₀ = β`,
`x_{j+1} = L⁻¹ x_j - e_j(x₀, …, x_j)` (YM3_main (III-5-15)). -/
def prefixRun (L : ℝ) (e : (j : ℕ) → (Fin (j + 1) → ℝ) → ℝ) (β : ℝ) (j : ℕ) : ℝ :=
  runPrefix L e β j (Fin.last j)

variable {L : ℝ} {e : (j : ℕ) → (Fin (j + 1) → ℝ) → ℝ} {β : ℝ}

/-- The prefixes are the restrictions of the run: `runPrefix j i = x_i`. -/
theorem runPrefix_apply (j : ℕ) (i : Fin (j + 1)) :
    runPrefix L e β j i = prefixRun L e β i := by
  induction j with
  | zero =>
    obtain rfl := Fin.fin_one_eq_zero i
    rfl
  | succ j ih =>
    induction i using Fin.lastCases with
    | last => rfl
    | cast i =>
      simp only [runPrefix, Fin.snoc_castSucc, ih, Fin.val_castSucc]

@[simp]
theorem prefixRun_zero : prefixRun L e β 0 = β :=
  rfl

/-- The recursion (III-5-15): `x_{j+1} = L⁻¹ x_j - e_j(x₀, …, x_j)`. -/
theorem prefixRun_succ (j : ℕ) :
    prefixRun L e β (j + 1) =
      L⁻¹ * prefixRun L e β j - e j (fun i : Fin (j + 1) ↦ prefixRun L e β i) := by
  have h : runPrefix L e β j = fun i : Fin (j + 1) ↦ prefixRun L e β i :=
    funext (runPrefix_apply j)
  simp only [prefixRun, runPrefix, Fin.snoc_last]
  rw [h]
  rfl

variable {B T : ℝ}

/-- The coefficient is read on the prefix: while the run stays at least `T` before `j`, the
increment `e_j(x₀, …, x_j)` is at most `B` in modulus. -/
theorem abs_coeff_le (he : ∀ j (p : Fin (j + 1) → ℝ), (∀ i, T ≤ p i) → |e j p| ≤ B) {j : ℕ}
    (hT : ∀ l < j + 1, T ≤ prefixRun L e β l) :
    |e j (fun i : Fin (j + 1) ↦ prefixRun L e β i)| ≤ B :=
  he j _ fun i ↦ hT i i.isLt

/-- **The flow bound** (YM3_main (II-132-36), (III-5-13)): while the run stays at least `T`
before `j`, `|x_j - L^{-(j-i)} x_i| ≤ B̄ (1 - L^{-(j-i)})`, `B̄ = L B / (L - 1)`. -/
theorem abs_prefixRun_sub_le (hL : 1 < L)
    (he : ∀ j (p : Fin (j + 1) → ℝ), (∀ i, T ≤ p i) → |e j p| ≤ B) {i j : ℕ} (hij : i ≤ j)
    (hT : ∀ l < j, T ≤ prefixRun L e β l) :
    |prefixRun L e β j - L⁻¹ ^ (j - i) * prefixRun L e β i| ≤
      L * B / (L - 1) * (1 - L⁻¹ ^ (j - i)) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hL0 : 0 < L := one_pos.trans hL
    have hq : 0 ≤ L⁻¹ := inv_nonneg.2 hL0.le
    have hc := abs_coeff_le he hT
    have h := ih fun l hl ↦ hT l (by omega)
    rw [prefixRun_succ, Nat.sub_add_comm hij, pow_succ]
    have key : L⁻¹ * prefixRun L e β j - e j (fun i : Fin (j + 1) ↦ prefixRun L e β i) -
        L⁻¹ ^ (j - i) * L⁻¹ * prefixRun L e β i =
        L⁻¹ * (prefixRun L e β j - L⁻¹ ^ (j - i) * prefixRun L e β i) -
          e j (fun i : Fin (j + 1) ↦ prefixRun L e β i) := by ring
    rw [key]
    calc _ ≤ |L⁻¹ * (prefixRun L e β j - L⁻¹ ^ (j - i) * prefixRun L e β i)| +
          |e j (fun i : Fin (j + 1) ↦ prefixRun L e β i)| := abs_sub _ _
      _ ≤ L⁻¹ * (L * B / (L - 1) * (1 - L⁻¹ ^ (j - i))) + B := by
        rw [abs_mul, abs_of_nonneg hq]
        exact add_le_add (mul_le_mul_of_nonneg_left h hq) hc
      _ = L * B / (L - 1) * (1 - L⁻¹ ^ (j - i) * L⁻¹) := by
        have : L - 1 ≠ 0 := (sub_pos.2 hL).ne'
        field_simp
        ring

/-! ### First passage -/

/-- **The first-passage data at the threshold `X`** (YM3_main §`sec:first-passage`, before
(III-1-8)): the pairs `(K, β)` such that the least index `j ≥ 0` with `x_j(β) ≤ X` is `K ≥ 1`. -/
def firstPassageData (L : ℝ) (e : (j : ℕ) → (Fin (j + 1) → ℝ) → ℝ) (X : ℝ) : Set (ℕ × ℝ) :=
  {p | 1 ≤ p.1 ∧ IsLeast {j | prefixRun L e p.2 j ≤ X} p.1}

variable {X : ℝ}

/-- Before its first passage the run stays above the threshold. -/
theorem lt_prefixRun_of_mem_firstPassageData {K : ℕ} (h : (K, β) ∈ firstPassageData L e X)
    {j : ℕ} (hj : j < K) : X < prefixRun L e β j :=
  lt_of_not_ge fun hle ↦ absurd (h.2.2 hle) (not_le.2 hj)

/-- **First passage exists and is unique** (YM3_main Proposition III-5-11; Corollary III-5-19:
the sets `𝒲_K = {β : (K, β) is a first-passage datum}` are pairwise disjoint with union
`(X, ∞)`): for a coefficient bounded by `B` on prefixes at least `T ≤ X` and `B̄ < X`, every
`β > X` has exactly one first-passage datum `(K, β)`. -/
theorem existsUnique_mem_firstPassageData (hL : 1 < L)
    (he : ∀ j (p : Fin (j + 1) → ℝ), (∀ i, T ≤ p i) → |e j p| ≤ B) (hTX : T ≤ X)
    (hBX : L * B / (L - 1) < X) (hβ : X < β) : ∃! K, (K, β) ∈ firstPassageData L e X := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (he 0 (fun _ ↦ T) fun _ ↦ le_rfl)
  have hL1 : 0 < L - 1 := sub_pos.2 hL
  have hBb : 0 ≤ L * B / (L - 1) := div_nonneg (mul_nonneg (one_pos.trans hL).le hB) hL1.le
  have hne : {j | prefixRun L e β j ≤ X}.Nonempty := by
    by_contra hemp
    have hall : ∀ j, X < prefixRun L e β j := fun j ↦
      lt_of_not_ge fun hle ↦ hemp ⟨j, hle⟩
    have hβ0 : 0 < β := hBb.trans_lt (hBX.trans hβ)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.2 hBX) hβ0)
      (inv_lt_one_of_one_lt₀ hL)
    have hflow := abs_prefixRun_sub_le (β := β) hL he (Nat.zero_le n)
      fun l _ ↦ hTX.trans (hall l).le
    rw [Nat.sub_zero, prefixRun_zero] at hflow
    have hq : 0 ≤ L⁻¹ ^ n := pow_nonneg (inv_nonneg.2 (one_pos.trans hL).le) n
    have h1 : L⁻¹ ^ n * β < X - L * B / (L - 1) := by
      rwa [lt_div_iff₀ hβ0] at hn
    have h2 := (abs_le.1 hflow).2
    have h3 : L * B / (L - 1) * (1 - L⁻¹ ^ n) ≤ L * B / (L - 1) :=
      mul_le_of_le_one_right hBb (sub_le_self _ hq)
    linarith [hall n]
  refine ⟨sInf {j | prefixRun L e β j ≤ X}, ⟨?_, Nat.sInf_mem hne, fun _ hj ↦ Nat.sInf_le hj⟩,
    fun K hK ↦ hK.2.unique ⟨Nat.sInf_mem hne, fun _ hj ↦ Nat.sInf_le hj⟩⟩
  refine Nat.one_le_iff_ne_zero.2 fun h0 ↦ ?_
  have hmem := Nat.sInf_mem hne
  change sInf _ = 0 at h0
  rw [h0] at hmem
  exact absurd (hmem : prefixRun L e β 0 ≤ X) (not_le.2 hβ)

variable {c : ℝ}

/-- **The window of a first passage** (YM3_main Proposition III-5-11, (III-5-12) and (III-5-14)):
at the threshold `X = L (c + B)` (`c = g⁻²`, `X_g = L (g⁻² + B♯)`, (III-1-5)), a first-passage
datum `(K, β)` has `c < x_K ≤ X < x_j` for `j < K`, and its label `L^{-K} β` obeys
`c + B (L - 2)/(L - 1) < L^{-K} β ≤ L (c + B̄) - B̄ L^{-K}`, `B̄ = L B / (L - 1)`. -/
theorem prefixRun_mem_window_of_mem_firstPassageData (hL : 1 < L)
    (he : ∀ j (p : Fin (j + 1) → ℝ), (∀ i, T ≤ p i) → |e j p| ≤ B) (hTX : T ≤ L * (c + B))
    {K : ℕ} (h : (K, β) ∈ firstPassageData L e (L * (c + B))) :
    (c < prefixRun L e β K ∧ prefixRun L e β K ≤ L * (c + B) ∧
      ∀ j < K, L * (c + B) < prefixRun L e β j) ∧
    c + B * (L - 2) / (L - 1) < L⁻¹ ^ K * β ∧
      L⁻¹ ^ K * β ≤ L * (c + L * B / (L - 1)) - L * B / (L - 1) * L⁻¹ ^ K := by
  have hL0 : 0 < L := one_pos.trans hL
  have hL1 : 0 < L - 1 := sub_pos.2 hL
  have hB : 0 ≤ B := (abs_nonneg _).trans (he 0 (fun _ ↦ T) fun _ ↦ le_rfl)
  have hBb : 0 ≤ L * B / (L - 1) := div_nonneg (mul_nonneg hL0.le hB) hL1.le
  have habove := fun j (hj : j < K) ↦ lt_prefixRun_of_mem_firstPassageData h hj
  have hT : ∀ l < K, T ≤ prefixRun L e β l := fun l hl ↦ hTX.trans (habove l hl).le
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by have := h.1; omega⟩
  have hK : prefixRun L e β (k + 1) ≤ L * (c + B) := h.2.1
  have hk := habove k (Nat.lt_succ_self k)
  have hc := abs_coeff_le (j := k) he fun l hl ↦ hT l hl
  -- `c < x_K`: `x_K = L⁻¹ x_{K-1} - b_K > L⁻¹ X - B = c`
  have hlow : c < prefixRun L e β (k + 1) := by
    rw [prefixRun_succ]
    have h1 : L⁻¹ * (L * (c + B)) < L⁻¹ * prefixRun L e β k :=
      mul_lt_mul_of_pos_left hk (inv_pos.2 hL0)
    rw [← mul_assoc, inv_mul_cancel₀ hL0.ne', one_mul] at h1
    linarith [(abs_le.1 hc).2]
  refine ⟨⟨hlow, hK, habove⟩, ?_, ?_⟩
  · -- `L · L^{-K} β ≥ x_{K-1} - B̄ (1 - L^{-(K-1)}) > X - B̄`
    have hflow := abs_prefixRun_sub_le (β := β) hL he (Nat.zero_le k)
      fun l hl ↦ hT l (by omega)
    rw [Nat.sub_zero, prefixRun_zero] at hflow
    have hq : 0 ≤ L⁻¹ ^ k := pow_nonneg (inv_nonneg.2 hL0.le) k
    have h2 := (abs_le.1 hflow).2
    have h3 : L * B / (L - 1) * (1 - L⁻¹ ^ k) ≤ L * B / (L - 1) :=
      mul_le_of_le_one_right hBb (sub_le_self _ hq)
    have h4 : L * (c + B) - L * B / (L - 1) < L⁻¹ ^ k * β := by linarith
    have h5 : L⁻¹ * (L * (c + B) - L * B / (L - 1)) < L⁻¹ * (L⁻¹ ^ k * β) :=
      mul_lt_mul_of_pos_left h4 (inv_pos.2 hL0)
    have h6 : L⁻¹ * (L * (c + B) - L * B / (L - 1)) = c + B * (L - 2) / (L - 1) := by
      field_simp
      ring
    rw [h6] at h5
    rwa [pow_succ, mul_comm (L⁻¹ ^ k) L⁻¹, mul_assoc]
  · -- `L^{-K} β ≤ x_K + B̄ (1 - L^{-K}) ≤ X + B̄ - B̄ L^{-K}`
    have hflow := abs_prefixRun_sub_le (β := β) hL he (Nat.zero_le (k + 1)) hT
    rw [Nat.sub_zero, prefixRun_zero] at hflow
    have h2 := (abs_le.1 hflow).1
    have h6 : L * (c + L * B / (L - 1)) = L * (c + B) + L * B / (L - 1) := by
      field_simp
      ring
    rw [h6]
    linarith

/-- **The common label interval** (YM3_main Corollary III-5-19, (III-5-20) left): for
`b ∈ I = (c + B̄, X - B̄]`, `X = L (c + B)`, `B̄ = L B / (L - 1)`, `0 ≤ c`, the pair `(K, L^K b)`
is a first-passage datum for every `K ≥ 1`. -/
theorem mk_mem_firstPassageData_of_mem_Ioc (hL : 1 < L)
    (he : ∀ j (p : Fin (j + 1) → ℝ), (∀ i, T ≤ p i) → |e j p| ≤ B) (hTX : T ≤ L * (c + B))
    (hc : 0 ≤ c) {b : ℝ}
    (hb : b ∈ Set.Ioc (c + L * B / (L - 1)) (L * (c + B) - L * B / (L - 1))) {K : ℕ}
    (hK : 1 ≤ K) : (K, (L : ℝ) ^ K * b) ∈ firstPassageData L e (L * (c + B)) := by
  have hL0 : 0 < L := one_pos.trans hL
  have hL1 : 0 < L - 1 := sub_pos.2 hL
  have hB : 0 ≤ B := (abs_nonneg _).trans (he 0 (fun _ ↦ T) fun _ ↦ le_rfl)
  have hBb : 0 ≤ L * B / (L - 1) := div_nonneg (mul_nonneg hL0.le hB) hL1.le
  have hb0 : 0 ≤ b := (add_nonneg hc hBb).trans hb.1.le
  -- the flow bound read at `0 ≤ j ≤ K`: `|x_j - L^{K-j} b| ≤ B̄`
  have hflow : ∀ j ≤ K, (∀ l < j, T ≤ prefixRun L e (L ^ K * b) l) →
      |prefixRun L e (L ^ K * b) j - L ^ (K - j) * b| ≤ L * B / (L - 1) := by
    intro j hj hT
    have h := abs_prefixRun_sub_le (β := L ^ K * b) hL he (Nat.zero_le j) hT
    rw [Nat.sub_zero, prefixRun_zero] at h
    have hpow : L⁻¹ ^ j * (L ^ K * b) = L ^ (K - j) * b := by
      rw [← mul_assoc, inv_pow, pow_sub₀ L hL0.ne' hj]
      ring
    rw [hpow] at h
    have hq : 0 ≤ L⁻¹ ^ j := pow_nonneg (inv_nonneg.2 hL0.le) j
    exact h.trans (mul_le_of_le_one_right hBb (sub_le_self _ hq))
  have habove : ∀ j < K, L * (c + B) < prefixRun L e (L ^ K * b) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have h := (abs_le.1 (hflow j hj.le fun l hl ↦ hTX.trans (ih l hl (hl.trans hj)).le)).1
      have hpow : L * b ≤ L ^ (K - j) * b := by
        have h1 : L ^ 1 ≤ L ^ (K - j) := pow_le_pow_right₀ hL.le (by omega)
        rw [pow_one] at h1
        exact mul_le_mul_of_nonneg_right h1 hb0
      have h6 : L * (c + L * B / (L - 1)) - L * B / (L - 1) = L * (c + B) := by
        field_simp
        ring
      have h7 : L * (c + L * B / (L - 1)) < L * b := mul_lt_mul_of_pos_left hb.1 hL0
      linarith
  refine ⟨hK, ?_, fun j hj ↦ ?_⟩
  · have h := (abs_le.1 (hflow K le_rfl fun l hl ↦ hTX.trans (habove l hl).le)).2
    rw [Nat.sub_self, pow_zero, one_mul] at h
    change prefixRun L e (L ^ K * b) K ≤ L * (c + B)
    linarith [hb.2]
  · by_contra hlt
    exact absurd (hj : prefixRun L e (L ^ K * b) j ≤ L * (c + B))
      (not_le.2 (habove j (not_le.1 hlt)))

end Renormalization
