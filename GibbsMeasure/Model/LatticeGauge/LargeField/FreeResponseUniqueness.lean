/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FreeResponseGradient

/-!
# Uniqueness of the free-response columns on the infinite lattice

`YM3/YM3_main.tex` @5d883a6, the uniqueness part of the free-response construction
(L42813–42851): "On the infinite lattice consider an exponentially decaying homogeneous solution.
The same pairing gives `Dh = 0`. Set `ϕ(x) = -ξ ∑_{n ≥ 0} h₁(x + n ξ e₁)`. Telescoping and
`Dh = 0` give `dϕ = h`. … Since `∂Q'ϕ = Q dϕ = 0`, decay gives `Q'ϕ = 0`. Decompose `ϕ` into its
restrictions to the fine blocks. Each restriction is an allowed test function in (I-82-31);
absolute summability permits their sum. Consequently `‖Δϕ‖²_ξ = ∑_y (d* h, Δ(ϕ 1_{B^j(y)}))_ξ = 0`,
`‖dϕ‖²_ξ = (ϕ, Δϕ)_ξ = 0`. Therefore `h = 0`, and the same crossing-face argument gives `ω = 0`."

* `tsum_fineDivergence_mul`: **summation by parts for the fine gradient** on `ℤ^ι`,
  `∑_x (d* F)(x) g(x) = ∑_b F(b) (d g)(b)` for an absolutely summable `F` and a bounded `g`;
* `exists_lineSum_primitive`: a curl-free absolutely summable field `E` is the fine gradient of the
  line sum `ϕ(x) = -ξ ∑_{n ≥ 0} E(⟨x + n e_μ, μ⟩)`, which is bounded by `ξ ∑ |E|` and tends to `0`
  along every ray in the direction `μ` (the source's `ϕ`, read in the integer fine coordinates);
* `eq_of_isFreeResponseColumn`: **two free-response columns of the same coarse bond coincide**,
  `h₁ = h₂` and `ω₁ = ω₂` (the source's argument above, the bound `|h| ≤ C e^{-δ|x|}` of the
  column class giving the absolute summability);
* `existsUnique_isFreeResponseColumn_iff`: the column system YM3-FREE-RESPONSE reduces to the
  existence of one column per coarse bond.

The existence of the columns (the compactness argument of L42853–42860) is
`exists_isFreeResponseColumn` (`FreeResponseExistence`).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Fields on `ℤ^ι` -/

section Sums

omit [Fintype ι] [LinearOrder ι] in
/-- **A function on `ℤ^ι` invariant under the unit shifts is constant.** -/
theorem eq_apply_zero_of_forall_add_single_int [Finite ι] [DecidableEq ι] {β : Type*}
    {g : (ι → ℤ) → β} (hg : ∀ y μ, g (y + Pi.single μ 1) = g y) (y : ι → ℤ) : g y = g 0 := by
  have := Fintype.ofFinite ι
  have hstep : ∀ (x : ι → ℤ) (μ : ι) (t : ℤ), g (x + t • Pi.single μ 1) = g x := by
    intro x μ t
    induction t using Int.induction_on with
    | zero => simp
    | succ t ih => rw [add_smul, one_smul, ← add_assoc, hg, ih]
    | pred t ih =>
      rw [← hg (x + (-(t : ℤ) - 1) • Pi.single μ 1) μ, add_assoc, sub_smul, one_smul,
        sub_add_cancel, ih]
  have hsum : ∀ s : Finset ι, g (∑ ν ∈ s, y ν • (Pi.single ν 1 : ι → ℤ)) = g 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert ν s hν ih => rw [sum_insert hν, add_comm, hstep, ih]
  have hy : y = ∑ ν, y ν • (Pi.single ν 1 : ι → ℤ) := by
    ext μ
    rw [Finset.sum_apply, Fintype.sum_eq_single μ fun ν hν ↦ by
      simp [Pi.single_eq_of_ne' hν]]
    simp
  rw [hy]
  exact hsum univ

omit [Fintype ι] [LinearOrder ι] in
/-- An absolutely summable family is bounded by the sum of its absolute values. -/
theorem abs_le_tsum_abs {α : Type*} {f : α → ℝ} (hf : Summable fun x ↦ |f x|) (x : α) :
    |f x| ≤ ∑' y, |f y| :=
  hf.le_tsum x fun _ _ ↦ abs_nonneg _

variable (L j : ℕ)

/-- The fine divergence of an absolutely summable field is absolutely summable. -/
theorem summable_abs_fineDivergence {F : LatticeLink (ι → ℤ) ι → ℝ}
    (hF : Summable fun b ↦ |F b|) : Summable fun x ↦ |fineDivergence L j F x| := by
  have hFμ (μ : ι) (a : ι → ℤ) : Summable fun x : ι → ℤ ↦ |F ⟨x + a, μ⟩| :=
    hF.comp_injective fun x y h ↦ add_right_cancel (congrArg LatticeLink.site h)
  have hFm (μ : ι) : Summable fun x : ι → ℤ ↦ |F ⟨x - Pi.single μ 1, μ⟩| := by
    simpa only [sub_eq_add_neg] using hFμ μ (-Pi.single μ 1)
  have hF0 (μ : ι) : Summable fun x : ι → ℤ ↦ |F ⟨x, μ⟩| := by simpa using hFμ μ 0
  refine ((summable_sum fun μ (_ : μ ∈ univ) ↦ (hFm μ).add (hF0 μ)).mul_left
    |(levelSpacing L j)⁻¹|).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun x ↦ ?_
  rw [fineDivergence, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun μ _ ↦ ?_)) (abs_nonneg _)
  exact abs_sub _ _

omit [Fintype ι] in
/-- The fine gradient of an absolutely summable site function is absolutely summable. -/
theorem summable_abs_fineGradient [Finite ι] {φ : (ι → ℤ) → ℝ}
    (hφ : Summable fun x ↦ |φ x|) : Summable fun b ↦ |fineGradient L j φ b| := by
  have := Fintype.ofFinite ι
  have h1 (μ : ι) : Summable fun x : ι → ℤ ↦ |φ (x + Pi.single μ 1)| :=
    hφ.comp_injective (add_left_injective _)
  rw [← (LatticeLink.equivProd (X := ι → ℤ) (ι := ι)).symm.summable_iff]
  refine (summable_prod_of_nonneg fun _ ↦ abs_nonneg _).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
  refine (summable_sum fun μ (_ : μ ∈ univ) ↦ ((h1 μ).add hφ).mul_left
    |(levelSpacing L j)⁻¹|).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
      fun x ↦ ?_
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  change |fineGradient L j φ ⟨x, μ⟩| ≤
    |(levelSpacing L j)⁻¹| * (|φ (x + Pi.single μ 1)| + |φ x|)
  rw [fineGradient, Abelian.gradient_apply, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)

end Sums

/-! ### Summation by parts for the fine gradient -/

section Gradient

variable (L j : ℕ)

/-- **Summation by parts for the fine gradient** on `ℤ^ι`: for an absolutely summable field `F`
on the links and a bounded `g` on the sites, `∑_x (d* F)(x) g(x) = ∑_b F(b) (d g)(b)`. -/
theorem tsum_fineDivergence_mul {F : LatticeLink (ι → ℤ) ι → ℝ} (hF : Summable fun b ↦ |F b|)
    {g : (ι → ℤ) → ℝ} {M : ℝ} (hg : ∀ x, |g x| ≤ M) :
    ∑' x, fineDivergence L j F x * g x = ∑' b, F b * fineGradient L j g b := by
  have hFμ (μ : ι) (a : ι → ℤ) : Summable fun x : ι → ℤ ↦ |F ⟨x + a, μ⟩| :=
    hF.comp_injective fun x y h ↦ add_right_cancel (congrArg LatticeLink.site h)
  have hF0 (μ : ι) : Summable fun x : ι → ℤ ↦ |F ⟨x, μ⟩| := by simpa using hFμ μ 0
  have hdg : ∀ b, |fineGradient L j g b| ≤ |(levelSpacing L j)⁻¹| * (2 * M) := by
    intro b
    rw [fineGradient, Abelian.gradient_apply, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    linarith [hg (b.target fun i ↦ Pi.single i 1), hg b.site]
  rw [tsum_latticeLink_eq_sum_tsum (summable_mul_of_abs_le hF hdg)]
  have s1 (μ : ι) : Summable fun x : ι → ℤ ↦ F ⟨x - Pi.single μ 1, μ⟩ * g x :=
    summable_mul_of_abs_le (by simpa only [sub_eq_add_neg] using hFμ μ (-Pi.single μ 1)) hg
  have s2 (μ : ι) : Summable fun x : ι → ℤ ↦ F ⟨x, μ⟩ * g x := summable_mul_of_abs_le (hF0 μ) hg
  have s3 (μ : ι) : Summable fun x : ι → ℤ ↦ F ⟨x, μ⟩ * g (x + Pi.single μ 1) :=
    summable_mul_of_abs_le (hF0 μ) fun x ↦ hg _
  have e1 (μ : ι) : ∑' x : ι → ℤ, F ⟨x - Pi.single μ 1, μ⟩ * g x =
      ∑' x : ι → ℤ, F ⟨x, μ⟩ * g (x + Pi.single μ 1) := by
    refine ((Equiv.addRight (Pi.single μ 1 : ι → ℤ)).tsum_eq
      (fun x ↦ F ⟨x - Pi.single μ 1, μ⟩ * g x)).symm.trans (tsum_congr fun x ↦ ?_)
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have hL : ∀ x, fineDivergence L j F x * g x = (levelSpacing L j)⁻¹ *
      ∑ μ, (F ⟨x - Pi.single μ 1, μ⟩ * g x - F ⟨x, μ⟩ * g x) := fun x ↦ by
    rw [fineDivergence, mul_assoc, Finset.sum_mul]
    simp only [sub_mul]
  simp_rw [hL]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun μ _ ↦ (s1 μ).sub (s2 μ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [(s1 μ).tsum_sub (s2 μ), e1, ← (s3 μ).tsum_sub (s2 μ), ← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  rw [fineGradient, Abelian.gradient_apply]
  simp only [LatticeLink.target]
  ring

omit [Fintype ι] in
/-- **The plaquette relation of a curl-free field**: `E(⟨y + e_μ, ν⟩) - E(⟨y, ν⟩) =
E(⟨y + e_ν, μ⟩) - E(⟨y, μ⟩)` for `μ ≠ ν`. -/
theorem sub_eq_sub_of_fineCurl_eq_zero [NeZero L] {E : LatticeLink (ι → ℤ) ι → ℝ}
    (hE : ∀ p, fineCurl L j E p = 0) (y : ι → ℤ) {μ ν : ι} (hμν : μ ≠ ν) :
    E ⟨y + Pi.single μ 1, ν⟩ - E ⟨y, ν⟩ = E ⟨y + Pi.single ν 1, μ⟩ - E ⟨y, μ⟩ := by
  have hξ : levelSpacing L j ≠ 0 :=
    (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j).ne'
  have hc (p : LatticePlaquette (ι → ℤ) ι) : Abelian.curl (Pi.single · 1) E p = 0 := by
    have h := hE p
    rw [fineCurl, mul_eq_zero] at h
    exact h.resolve_left (inv_ne_zero hξ)
  rcases lt_or_gt_of_ne hμν with h | h
  · have := hc ⟨y, μ, ν, h⟩
    simp only [Abelian.curl_apply] at this
    linarith
  · have := hc ⟨y, ν, μ, h⟩
    simp only [Abelian.curl_apply] at this
    linarith

end Gradient

/-! ### The line-sum primitive -/

section Primitive

variable (L j : ℕ)

omit [Fintype ι] [LinearOrder ι] in
/-- The links `⟨x + n e_μ, ν⟩`, `n ∈ ℕ`, along a ray are distinct. -/
theorem injective_rayLink [DecidableEq ι] (x : ι → ℤ) (μ ν : ι) :
    Function.Injective fun n : ℕ ↦
      (⟨x + (n : ℤ) • Pi.single μ 1, ν⟩ : LatticeLink (ι → ℤ) ι) := by
  intro n m h
  have h1 := congrFun (congrArg LatticeLink.site h) μ
  simpa using h1

omit [Fintype ι] [LinearOrder ι] in
/-- An absolutely summable field is summable along every ray. -/
theorem summable_rayLink [DecidableEq ι] {E : LatticeLink (ι → ℤ) ι → ℝ}
    (hE : Summable fun b ↦ |E b|) (x : ι → ℤ) (μ ν : ι) :
    Summable fun n : ℕ ↦ E ⟨x + (n : ℤ) • Pi.single μ 1, ν⟩ :=
  (hE.comp_injective (injective_rayLink x μ ν)).of_abs

/-- `∑_{n ≥ 0} (g(n + 1) - g(n)) = -g(0)` for a summable `g`. -/
theorem tsum_nat_succ_sub {g : ℕ → ℝ} (hg : Summable g) : ∑' n, (g (n + 1) - g n) = -g 0 := by
  rw [((summable_nat_add_iff 1).2 hg).tsum_sub hg, hg.tsum_eq_zero_add]
  ring

omit [Fintype ι] in
/-- **The line-sum primitive** (YM3 L42839–42849, "Set `ϕ(x) = -ξ ∑_{n ≥ 0} h₁(x + n ξ e₁)`.
Telescoping and `Dh = 0` give `dϕ = h`"): for an absolutely summable curl-free field `E` and a
direction `μ`, `ϕ(x) = -ξ ∑_{n ≥ 0} E(⟨x + n e_μ, μ⟩)` has `d ϕ = E`, `|ϕ| ≤ ξ ∑ |E|`, and
`ϕ(x + k e_μ) → 0` as `k → ∞`. -/
theorem exists_lineSum_primitive [NeZero L] {E : LatticeLink (ι → ℤ) ι → ℝ}
    (hE : Summable fun b ↦ |E b|) (hc : ∀ p, fineCurl L j E p = 0) (μ : ι) :
    ∃ φ : (ι → ℤ) → ℝ, (∀ b, E b = fineGradient L j φ b) ∧
      (∀ x, |φ x| ≤ levelSpacing L j * ∑' b, |E b|) ∧
      ∀ x, Tendsto (fun k : ℕ ↦ φ (x + (k : ℤ) • Pi.single μ 1)) atTop (𝓝 0) := by
  have hξ : 0 < levelSpacing L j := levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
  refine ⟨fun x ↦ -(levelSpacing L j * ∑' n : ℕ, E ⟨x + (n : ℤ) • Pi.single μ 1, μ⟩), ?_, ?_, ?_⟩
  · rintro ⟨x, ν⟩
    have hpt (n : ℕ) : E ⟨x + Pi.single ν 1 + (n : ℤ) • Pi.single μ 1, μ⟩ -
        E ⟨x + (n : ℤ) • Pi.single μ 1, μ⟩ = E ⟨x + ((n + 1 : ℕ) : ℤ) • Pi.single μ 1, ν⟩ -
          E ⟨x + (n : ℤ) • Pi.single μ 1, ν⟩ := by
      have e1 : x + ((n + 1 : ℕ) : ℤ) • Pi.single μ 1 =
          x + (n : ℤ) • Pi.single μ 1 + Pi.single μ 1 := by
        push_cast
        module
      have e2 : x + Pi.single ν 1 + (n : ℤ) • Pi.single μ 1 =
          x + (n : ℤ) • Pi.single μ 1 + Pi.single ν 1 := by abel
      rw [e1, e2]
      by_cases hνμ : ν = μ
      · subst hνμ
        rfl
      · exact sub_eq_sub_of_fineCurl_eq_zero L j hc _ hνμ
    have hsum : ∑' n : ℕ, (E ⟨x + ((n + 1 : ℕ) : ℤ) • Pi.single μ 1, ν⟩ -
        E ⟨x + (n : ℤ) • Pi.single μ 1, ν⟩) = -E ⟨x + ((0 : ℕ) : ℤ) • Pi.single μ 1, ν⟩ :=
      tsum_nat_succ_sub (summable_rayLink hE x μ ν)
    rw [← tsum_congr hpt, (summable_rayLink hE (x + Pi.single ν 1) μ μ).tsum_sub
      (summable_rayLink hE x μ μ)] at hsum
    simp only [Nat.cast_zero, zero_smul, add_zero] at hsum
    rw [fineGradient, Abelian.gradient_apply]
    simp only [LatticeLink.target]
    have hξ0 : levelSpacing L j ≠ 0 := hξ.ne'
    calc E ⟨x, ν⟩ = (levelSpacing L j)⁻¹ * (levelSpacing L j * E ⟨x, ν⟩) := by field_simp
      _ = _ := by
        congr 1
        linear_combination (levelSpacing L j) * hsum
  · intro x
    rw [abs_neg, abs_mul, abs_of_pos hξ]
    refine mul_le_mul_of_nonneg_left ?_ hξ.le
    have hs := (hE.comp_injective (injective_rayLink x μ μ))
    refine (norm_tsum_le_tsum_norm (f := fun n : ℕ ↦ E ⟨x + (n : ℤ) • Pi.single μ 1, μ⟩)
      (by simpa only [Real.norm_eq_abs, Function.comp_def] using hs)).trans ?_
    simpa only [Real.norm_eq_abs, Function.comp_def] using
      tsum_comp_le_tsum_of_inj hE (fun _ ↦ abs_nonneg _) (injective_rayLink x μ μ)
  · intro x
    have h := (tendsto_sum_nat_add fun n : ℕ ↦ E ⟨x + (n : ℤ) • Pi.single μ 1, μ⟩).const_mul
      (levelSpacing L j)
    rw [mul_zero] at h
    have e (k n : ℕ) : x + (k : ℤ) • Pi.single μ 1 + (n : ℤ) • Pi.single μ 1 =
        x + ((n + k : ℕ) : ℤ) • Pi.single μ 1 := by
      push_cast
      module
    simpa only [e, neg_zero] using h.neg

end Primitive

/-! ### Uniqueness of the columns -/

section Uniqueness

variable (L j : ℕ)

/-- The fine divergence is additive in its field. -/
theorem fineDivergence_sub (f g : LatticeLink (ι → ℤ) ι → ℝ) (x : ι → ℤ) :
    fineDivergence L j (f - g) x = fineDivergence L j f x - fineDivergence L j g x := by
  simp only [fineDivergence, Pi.sub_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- **The blockwise mean of the line-sum primitive vanishes** (YM3 L42849, "Since
`∂Q'ϕ = Qdϕ = 0`, decay gives `Q'ϕ = 0`"): a site function `ϕ` with `Q dϕ = 0` that tends to `0`
along the rays in one direction has `∑_{m ∈ B} ϕ(L^j y + m) = 0` on every block. -/
theorem sum_blockOffsets_eq_zero_of_straightAverage [NeZero L] {φ : (ι → ℤ) → ℝ}
    (hQ : ∀ c, straightAverage L j (fineGradient L j φ) c = 0) {μ : ι}
    (hφ : ∀ x, Tendsto (fun k : ℕ ↦ φ (x + (k : ℤ) • Pi.single μ 1)) atTop (𝓝 0))
    (y : ι → ℤ) :
    ∑ m ∈ (blockOffsets (L ^ j) : Finset (ι → ℤ)), φ (((L ^ j : ℕ) : ℤ) • y + m) = 0 := by
  have hS : 0 < L ^ j := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hconst : ∀ z, scalarAverage L j φ z = scalarAverage L j φ 0 :=
    eq_apply_zero_of_forall_add_single_int fun z ν ↦ by
      have h := hQ ⟨z, ν⟩
      rw [straightAverage_fineGradient] at h
      exact sub_eq_zero.1 h
  have hlim : Tendsto (fun k : ℕ ↦ scalarAverage L j φ ((k : ℤ) • Pi.single μ 1)) atTop
      (𝓝 0) := by
    have hm : ∀ m ∈ (blockOffsets (L ^ j) : Finset (ι → ℤ)), Tendsto (fun k : ℕ ↦
        φ (((L ^ j : ℕ) : ℤ) • ((k : ℤ) • Pi.single μ 1) + m)) atTop (𝓝 0) := by
      intro m _
      have hk : Tendsto (fun k : ℕ ↦ L ^ j * k) atTop atTop :=
        tendsto_id.const_mul_atTop' hS
      refine ((hφ m).comp hk).congr fun k ↦ ?_
      simp only [Function.comp_apply]
      congr 1
      push_cast
      module
    have := (tendsto_finsetSum _ hm).const_mul ((L : ℝ) ^ (j * Fintype.card ι))⁻¹
    simpa only [Finset.sum_const_zero, mul_zero, scalarAverage] using this
  have h0 : scalarAverage L j φ 0 = 0 := by
    have := hlim
    simp only [hconst] at this
    exact tendsto_nhds_unique tendsto_const_nhds this
  have hy := (hconst y).trans h0
  rw [scalarAverage, mul_eq_zero] at hy
  exact hy.resolve_left (inv_ne_zero (pow_ne_zero _ hL.ne'))

/-- **A homogeneous solution of the column system vanishes** (YM3 L42833–42849): an absolutely
summable field `E` with `Q E = 0`, `Dᵀ D E = Qᵀ Ω` and `(d* E, Δχ)_ξ = 0` for every `χ` supported
in one fine block with zero sum there is zero. The pairing gives `D E = 0`; the line sum `ϕ` of
`exists_lineSum_primitive` has `dϕ = E` and `Q'ϕ = 0`; its block restrictions are test functions,
so `‖Δϕ‖² = 0` (`d* E = Δϕ`), and `‖E‖² = (ϕ, d* E) = 0`. -/
theorem eq_zero_of_straightAverage_eq_zero_of_gauge [NeZero L]
    {E Ω : LatticeLink (ι → ℤ) ι → ℝ} (hE : Summable fun b ↦ |E b|)
    (hQ : ∀ c, straightAverage L j E c = 0)
    (hDD : ∀ b, fineCurlTranspose L j (fineCurl L j E) b = straightAverageTranspose L j Ω b)
    (hgauge : ∀ (y : ι → ℤ) (χ : (ι → ℤ) → ℝ),
      (∀ x, χ x ≠ 0 → x - ((L ^ j : ℕ) : ℤ) • y ∈ (blockOffsets (L ^ j) : Finset (ι → ℤ))) →
      ∑ m ∈ (blockOffsets (L ^ j) : Finset (ι → ℤ)), χ (((L ^ j : ℕ) : ℤ) • y + m) = 0 →
        ∑' x, fineDivergence L j E x * fineLaplacian L j χ x = 0) : E = 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨μ⟩⟩
  · funext b
    exact isEmptyElim b.dir
  have hS : 0 < L ^ j := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
  have hξ : 0 < levelSpacing L j := levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
  obtain ⟨φ, hφE, hφb, hφt⟩ := exists_lineSum_primitive L j hE
    (fineCurl_eq_zero_of_straightAverage_eq_zero L j hE hQ hDD) μ
  have hgrad : fineGradient L j φ = E := funext fun b ↦ (hφE b).symm
  have hMφ : 0 ≤ levelSpacing L j * ∑' b, |E b| :=
    mul_nonneg hξ.le (tsum_nonneg fun _ ↦ abs_nonneg _)
  have hblock := sum_blockOffsets_eq_zero_of_straightAverage L j (hgrad ▸ hQ) hφt
  set ψ := fineDivergence L j E with hψd
  have hψ : Summable fun x ↦ |ψ x| := summable_abs_fineDivergence L j hE
  have hψb : ∀ x, |ψ x| ≤ ∑' x, |ψ x| := abs_le_tsum_abs hψ
  have hdψ : Summable fun b ↦ |fineGradient L j ψ b| := summable_abs_fineGradient L j hψ
  have hΔψ : Summable fun x ↦ |fineDivergence L j (fineGradient L j ψ) x| :=
    summable_abs_fineDivergence L j hdψ
  -- every block restriction of `ϕ` is a test function
  have htest : ∀ y : ι → ℤ, ∑' x, fineDivergence L j (fineGradient L j ψ) x *
      (if intBlockIndex (L ^ j) x = y then φ x else 0) = 0 := by
    intro y
    set χ : (ι → ℤ) → ℝ := fun x ↦ if intBlockIndex (L ^ j) x = y then φ x else 0 with hχd
    have hχ : Summable fun x ↦ |χ x| := by
      refine summable_of_hasFiniteSupport ((finite_setOf_intBlockIndex_eq hS y).subset ?_)
      intro x hx
      by_contra hn
      have hn' : intBlockIndex (L ^ j) x ≠ y := hn
      exact hx (by simp only [hχd, hn', ite_false, abs_zero])
    have hχb : ∀ x, |χ x| ≤ levelSpacing L j * ∑' b, |E b| := fun x ↦ by
      simp only [hχd]
      split_ifs
      · exact hφb x
      · rw [abs_zero]
        exact hMφ
    have hdχ : Summable fun b ↦ |fineGradient L j χ b| := summable_abs_fineGradient L j hχ
    have hΔχ : Summable fun x ↦ |fineLaplacian L j χ x| := summable_abs_fineDivergence L j hdχ
    have h0 := hgauge y χ (fun x hx ↦ by
        have hx' : intBlockIndex (L ^ j) x = y := by
          by_contra hn
          exact hx (by simp only [hχd, hn, ite_false])
        have := sub_smul_intBlockIndex_mem hS x
        rwa [hx'] at this)
      (by
        rw [← hblock y]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp only [hχd, intBlockIndex_smul_add hS y m hm, ite_true])
    have e1 : ∑' x, ψ x * fineLaplacian L j χ x =
        ∑' b, fineGradient L j χ b * fineGradient L j ψ b := by
      rw [← tsum_fineDivergence_mul L j hdχ hψb]
      exact tsum_congr fun x ↦ mul_comm _ _
    have e2 : ∑' b, fineGradient L j ψ b * fineGradient L j χ b =
        ∑' x, fineDivergence L j (fineGradient L j ψ) x * χ x :=
      (tsum_fineDivergence_mul L j hdψ hχb).symm
    rw [← e2, ← h0, e1]
    exact tsum_congr fun b ↦ mul_comm _ _
  -- `‖Δϕ‖² = 0`, summing the block tests
  have hf : Summable fun x ↦ fineDivergence L j (fineGradient L j ψ) x * φ x :=
    summable_mul_of_abs_le hΔψ hφb
  have hfib := hf.hasSum.tsum_fiberwise (intBlockIndex (L ^ j))
  have hfib0 : ∀ y : ι → ℤ, ∑' x : (intBlockIndex (L ^ j)) ⁻¹' {y},
      fineDivergence L j (fineGradient L j ψ) x * φ x = 0 := fun y ↦ by
    refine (_root_.tsum_subtype ((intBlockIndex (L ^ j)) ⁻¹' {y})
      (fun x ↦ fineDivergence L j (fineGradient L j ψ) x * φ x)).trans ?_
    rw [← htest y]
    refine tsum_congr fun x ↦ ?_
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, mul_ite, mul_zero]
  simp only [hfib0] at hfib
  have hΔ0 : ∑' x, fineDivergence L j (fineGradient L j ψ) x * φ x = 0 :=
    hfib.unique hasSum_zero
  have hψψ : ∑' x, ψ x * ψ x = 0 := by
    rw [← hΔ0, tsum_fineDivergence_mul L j hdψ hφb, hgrad,
      show (∑' b, fineGradient L j ψ b * E b) = ∑' b, E b * fineGradient L j ψ b from
        tsum_congr fun b ↦ mul_comm _ _, ← tsum_fineDivergence_mul L j hE hψb]
  have hψ0 : ∀ x, ψ x = 0 := by
    have hs : Summable fun x ↦ ψ x * ψ x := summable_mul_of_abs_le hψ hψb
    have hz := (hasSum_zero_iff_of_nonneg fun x ↦ mul_self_nonneg (ψ x)).1 (hψψ ▸ hs.hasSum)
    exact fun x ↦ mul_self_eq_zero.1 (congrFun hz x)
  -- `‖E‖² = (ϕ, d* E) = 0`
  have hEE : ∑' b, E b * E b = 0 := by
    have h1 : ∑' b, E b * fineGradient L j φ b = ∑' x, ψ x * φ x :=
      (tsum_fineDivergence_mul L j hE hφb).symm
    rw [hgrad] at h1
    rw [h1]
    simp only [hψ0, zero_mul, tsum_zero]
  have hs : Summable fun b ↦ E b * E b := summable_mul_of_abs_le hE (abs_le_tsum_abs hE)
  have hz := (hasSum_zero_iff_of_nonneg fun b ↦ mul_self_nonneg (E b)).1 (hEE ▸ hs.hasSum)
  funext b
  exact mul_self_eq_zero.1 (congrFun hz b)

/-- **Two free-response columns of the same coarse bond coincide** (YM3 L42833–42851, the
uniqueness of (I-82-31) on the infinite lattice): if `(h₁, ω₁)` and `(h₂, ω₂)` both solve
`Dᵀ D h = Qᵀ ω`, `Q h = δ_c` and the blockwise gauge condition, with exponential decay, then
`h₁ = h₂` (`eq_zero_of_straightAverage_eq_zero_of_gauge` at `E = h₁ - h₂`) and `ω₁ = ω₂` ("the
same crossing-face argument gives `ω = 0`": at the top bond of the straight paths of `c'` only
`ω(c')` contributes to `Qᵀ ω`, `straightAverageTranspose_topLink`). -/
theorem eq_of_isFreeResponseColumn [NeZero L] {c : LatticeLink (ι → ℤ) ι}
    {h₁ ω₁ h₂ ω₂ : LatticeLink (ι → ℤ) ι → ℝ} (H₁ : IsFreeResponseColumn L j c h₁ ω₁)
    (H₂ : IsFreeResponseColumn L j c h₂ ω₂) : h₁ = h₂ ∧ ω₁ = ω₂ := by
  have hξ : 0 < levelSpacing L j := levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hs₁ : Summable fun b ↦ |h₁ b| := by
    obtain ⟨C, δ, hδ, hb⟩ := H₁.1
    exact summable_abs_of_le_exp hδ hb
  have hs₂ : Summable fun b ↦ |h₂ b| := by
    obtain ⟨C, δ, hδ, hb⟩ := H₂.1
    exact summable_abs_of_le_exp hδ hb
  have hE : Summable fun b ↦ |(h₁ - h₂) b| :=
    (hs₁.add hs₂).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun b ↦ abs_sub _ _
  have hQ : ∀ c', straightAverage L j (h₁ - h₂) c' = 0 := fun c' ↦ by
    rw [straightAverage_sub, H₁.2.2.1, H₂.2.2.1, sub_self]
  have hc : fineCurl L j (h₁ - h₂) = fineCurl L j h₁ - fineCurl L j h₂ :=
    funext fun p ↦ fineCurl_sub L j h₁ h₂ p
  have hDD : ∀ b, fineCurlTranspose L j (fineCurl L j (h₁ - h₂)) b =
      straightAverageTranspose L j (ω₁ - ω₂) b := fun b ↦ by
    rw [hc, fineCurlTranspose_sub, straightAverageTranspose_sub, H₁.2.1, H₂.2.1]
  have hgauge : ∀ (y : ι → ℤ) (χ : (ι → ℤ) → ℝ),
      (∀ x, χ x ≠ 0 → x - ((L ^ j : ℕ) : ℤ) • y ∈ (blockOffsets (L ^ j) : Finset (ι → ℤ))) →
      ∑ m ∈ (blockOffsets (L ^ j) : Finset (ι → ℤ)), χ (((L ^ j : ℕ) : ℤ) • y + m) = 0 →
        ∑' x, fineDivergence L j (h₁ - h₂) x * fineLaplacian L j χ x = 0 := by
    intro y χ hsupp hsum
    have hS : 0 < L ^ j := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
    have hχ : Summable fun x ↦ |χ x| := by
      refine summable_of_hasFiniteSupport ((finite_setOf_intBlockIndex_eq hS y).subset ?_)
      intro x hx
      have hx' : χ x ≠ 0 := fun h0 ↦ hx (by simp only [h0, abs_zero])
      have hm := hsupp x hx'
      have : intBlockIndex (L ^ j) (((L ^ j : ℕ) : ℤ) • y + (x - ((L ^ j : ℕ) : ℤ) • y)) = y :=
        intBlockIndex_smul_add hS y _ hm
      rwa [add_sub_cancel] at this
    have hΔχ : Summable fun x ↦ |fineLaplacian L j χ x| :=
      summable_abs_fineDivergence L j (summable_abs_fineGradient L j hχ)
    have hd (h : LatticeLink (ι → ℤ) ι → ℝ) (hh : Summable fun b ↦ |h b|) :
        Summable fun x ↦ fineDivergence L j h x * fineLaplacian L j χ x :=
      (summable_mul_of_abs_le hΔχ (abs_le_tsum_abs (summable_abs_fineDivergence L j hh))).congr
        fun x ↦ mul_comm _ _
    have e (H : IsFreeResponseColumn L j c h₁ ω₁ ∨ True) (h : LatticeLink (ι → ℤ) ι → ℝ)
        (ω : LatticeLink (ι → ℤ) ι → ℝ) (Hh : IsFreeResponseColumn L j c h ω) :
        ∑' x, fineDivergence L j h x * fineLaplacian L j χ x = 0 := by
      have h0 := Hh.2.2.2 y χ hsupp hsum
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (pow_ne_zero 3 hξ.ne')
      · exact h
    simp only [fineDivergence_sub, sub_mul]
    rw [(hd h₁ hs₁).tsum_sub (hd h₂ hs₂), e (Or.inr trivial) h₁ ω₁ H₁,
      e (Or.inr trivial) h₂ ω₂ H₂, sub_zero]
  have hE0 := eq_zero_of_straightAverage_eq_zero_of_gauge L j hE hQ hDD hgauge
  have h12 : h₁ = h₂ := sub_eq_zero.1 hE0
  refine ⟨h12, funext fun c' ↦ ?_⟩
  have htop := straightAverageTranspose_topLink L j (ω₁ - ω₂) c'
  rw [← hDD, hE0] at htop
  have hz : fineCurlTranspose L j (fineCurl L j (0 : LatticeLink (ι → ℤ) ι → ℝ)) = 0 := by
    funext b
    simp [fineCurlTranspose, fineCurl]
  rw [hz, Pi.zero_apply] at htop
  have hK : (levelSpacing L j ^ 3)⁻¹ * (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) *
      ((L ^ j : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((L ^ j : ℕ) : ℝ) :=
      Nat.cast_pos.2 (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j)
    positivity
  have := (mul_eq_zero.1 htop.symm).resolve_left hK
  rw [Pi.sub_apply] at this
  exact sub_eq_zero.1 this

/-- **The column system reduces to existence** (YM3-FREE-RESPONSE): a coarse bond has exactly one
free-response column as soon as it has one (`eq_of_isFreeResponseColumn`). -/
theorem existsUnique_isFreeResponseColumn_iff [NeZero L] (c : LatticeLink (ι → ℤ) ι) :
    (∃! hω : (LatticeLink (ι → ℤ) ι → ℝ) × (LatticeLink (ι → ℤ) ι → ℝ),
      IsFreeResponseColumn L j c hω.1 hω.2) ↔
    ∃ hω : (LatticeLink (ι → ℤ) ι → ℝ) × (LatticeLink (ι → ℤ) ι → ℝ),
      IsFreeResponseColumn L j c hω.1 hω.2 := by
  refine ⟨fun h ↦ h.exists, fun ⟨hω, H⟩ ↦ ⟨hω, H, fun hω' H' ↦ ?_⟩⟩
  obtain ⟨e1, e2⟩ := eq_of_isFreeResponseColumn L j H' H
  exact Prod.ext e1 e2

/-- **The kernel is the column**: if `(h, ω)` is a free-response column of `c`, then
`𝔨^c = h` (`freeResponseKernel` reads the unique column). -/
theorem freeResponseKernel_eq_of_isFreeResponseColumn [NeZero L] {c : LatticeLink (ι → ℤ) ι}
    {h ω : LatticeLink (ι → ℤ) ι → ℝ} (H : IsFreeResponseColumn L j c h ω) :
    freeResponseKernel L j c = h := by
  have hu := (existsUnique_isFreeResponseColumn_iff L j c).2 ⟨(h, ω), H⟩
  funext b
  rw [freeResponseKernel, dite_eq_left hu]
  exact congrFun (eq_of_isFreeResponseColumn L j hu.exists.choose_spec H).1 b

end Uniqueness

end LatticeGauge.LargeField
