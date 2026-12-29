/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincareOneForm
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Poincaré inequality for `1`-forms in an axial gauge on a rectangle

On the box `ι → Fin n` (`d = #ι` directions, `ι` linearly ordered), the rectangle `x ≤ D`
(`D κ < n`) has the links `rectLinks D μ` (the sites `x ≤ D` with `x μ + 1 ≤ D μ`) and the
plaquettes `rectPlaquettes D ν μ`. The **comb tree** of the rectangle is the axial tree whose links
of direction `μ` have all the earlier coordinates `x κ`, `κ < μ`, equal to `0`.

**Theorem** (`sum_norm_sq_le_of_combTree`). If a `1`-form `A` with values in a normed group
vanishes on the comb tree, and every side `D κ ≤ D₀`, then

  `∑_μ ∑_{x ∈ rectLinks D μ} ‖A μ x‖² ≤ (d - 1) D₀² (D₀ + 1)^{d - 2}
    ∑_{ν < μ} ∑_{y ∈ rectPlaquettes D ν μ} ‖boxCurl A ν μ y‖²`,

each plaquette counted once (research note RS18, round 2, (13.7)). With `d = 4` and `D₀ = 100 M`
this gives T. Bałaban, CMP 122 (1989) 355, (1.8), with its constant `d (100 M)^{d+1} = 4 (100 M)⁵`
(`sum_norm_sq_le_four_mul_pow_five_of_combTree`, from `3 D² (D + 1)² ≤ 4 D⁵`, RS18 (13.9)); for
general `d` it gives `d D₀^{d+1}` when `3 ≤ D₀` and `d ≤ D₀ + 2`
(`sum_norm_sq_le_card_mul_pow_of_combTree`).

**Proof.** The curl identity along the sweep (`eq_sum_boxCurl_combSweep`, RS18 (13.8)):
`A μ x = ∑_{ν < μ} ∑_{j < x ν} curl_{ν μ}(x^{(ν, j)})`, `x^{(ν, j)}` the site `x` with the
coordinates before `ν` set to `0` and the coordinate `ν` set to `j` (`combSweep`). It is proved by
induction on `∑_{κ < μ} x κ`: lowering the first nonzero earlier coordinate `ν₀` by one changes
`A μ` by the curl of the plaquette below, whose `ν₀`-links are tree links. There are at most
`(d - 1) D₀` terms (Cauchy–Schwarz), and a plaquette of the `νμ`-plane occurs for at most
`D₀ (D₀ + 1)^{d - 2}` links of direction `μ` (`sum_sum_combSweep_le`: the earlier coordinates of
the link are free, the coordinate `ν` exceeds the plaquette's, the later ones are fixed).

## Searches

Mathlib `d13f23b7`: no discrete Poincaré inequality for forms (see `BoxPoincareOneForm`). The
carrier's `exists_sum_norm_sub_boxGradient_sq_le` is the inequality modulo gradients (the Landau
slice, constant `n² / 8`); `Abelian/AxialCoercive` is the block-average form on the torus. Neither
is the axial-slice inequality on a rectangle.
-/

@[expose] public section

open Finset Function

variable {ι E : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]

/-! ### The rectangle, its comb tree and the sweep -/

section Defs

variable (n) in
/-- **The links of direction `μ` of the rectangle `x ≤ D`** of the box `ι → Fin n`. -/
def rectLinks (D : ι → ℕ) (μ : ι) : Finset (ι → Fin n) :=
  univ.filter fun x ↦ (∀ κ, (x κ : ℕ) ≤ D κ) ∧ (x μ : ℕ) + 1 ≤ D μ

variable (n) in
/-- **The plaquettes of the `νμ`-plane of the rectangle `x ≤ D`.** -/
def rectPlaquettes (D : ι → ℕ) (ν μ : ι) : Finset (ι → Fin n) :=
  univ.filter fun x ↦ (∀ κ, (x κ : ℕ) ≤ D κ) ∧ (x ν : ℕ) + 1 ≤ D ν ∧ (x μ : ℕ) + 1 ≤ D μ

/-- **The sweep site** `x^{(ν, j)}`: the coordinates before `ν` set to `0`, the coordinate `ν` set
to `j`, the later coordinates those of `x`. -/
def combSweep (ν : ι) (j : Fin n) (x : ι → Fin n) : ι → Fin n :=
  fun κ ↦ if κ < ν then 0 else if κ = ν then j else x κ

omit [NeZero n] in
theorem mem_rectLinks {D : ι → ℕ} {μ : ι} {x : ι → Fin n} :
    x ∈ rectLinks n D μ ↔ (∀ κ, (x κ : ℕ) ≤ D κ) ∧ (x μ : ℕ) + 1 ≤ D μ := by
  simp [rectLinks]

omit [NeZero n] in
theorem mem_rectPlaquettes {D : ι → ℕ} {ν μ : ι} {x : ι → Fin n} :
    x ∈ rectPlaquettes n D ν μ ↔
      (∀ κ, (x κ : ℕ) ≤ D κ) ∧ (x ν : ℕ) + 1 ≤ D ν ∧ (x μ : ℕ) + 1 ≤ D μ := by
  simp [rectPlaquettes]

end Defs

/-! ### The curl identity along the sweep -/

section Identity

variable [AddCommGroup E] {D : ι → ℕ} {A : ι → (ι → Fin n) → E}

omit [NeZero n] in
/-- `Iio a = insert b (Iio b)` in `Fin n` when `b + 1 = a`. -/
theorem Fin.Iio_eq_insert_of_val_add_one_eq {a b : Fin n} (hb : (b : ℕ) + 1 = a) :
    Iio a = insert b (Iio b) := by
  ext c
  simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.ext_iff]
  omega

/-- `Iio 0 = ∅` in `Fin n`. -/
theorem Fin.Iio_zero_eq_empty : Iio (0 : Fin n) = ∅ :=
  eq_empty_of_forall_notMem fun c hc ↦ by
    have := Fin.lt_def.1 (mem_Iio.1 hc)
    simp at this

/-- **The curl identity along the sweep** (RS18 (13.8)): if `A` vanishes on the comb tree of the
rectangle, then on every link of direction `μ` of the rectangle
`A μ x = ∑_{ν < μ} ∑_{j < x ν} curl_{ν μ}(x^{(ν, j)})`. -/
theorem eq_sum_boxCurl_combSweep (hDn : ∀ κ, D κ < n)
    (hA : ∀ μ, ∀ x ∈ rectLinks n D μ, (∀ κ < μ, (x κ : ℕ) = 0) → A μ x = 0) (μ : ι) :
    ∀ x ∈ rectLinks n D μ, A μ x =
      ∑ ν ∈ univ.filter (· < μ), ∑ j ∈ Iio (x ν), boxCurl A ν μ (combSweep ν j x) := by
  suffices h : ∀ m, ∀ x ∈ rectLinks n D μ, ∑ κ ∈ univ.filter (· < μ), (x κ : ℕ) = m →
      A μ x = ∑ ν ∈ univ.filter (· < μ), ∑ j ∈ Iio (x ν), boxCurl A ν μ (combSweep ν j x) from
    fun x hx ↦ h _ x hx rfl
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih x hx hm
  obtain ⟨hxD, hxμ⟩ := mem_rectLinks.1 hx
  by_cases h0 : ∀ κ < μ, (x κ : ℕ) = 0
  · rw [hA μ x hx h0]
    refine (sum_eq_zero fun ν hν ↦ ?_).symm
    have hν0 : x ν = 0 := Fin.ext (by simpa using h0 ν (mem_filter.1 hν).2)
    rw [hν0, Fin.Iio_zero_eq_empty, sum_empty]
  -- the first nonzero earlier coordinate
  have hne : (univ.filter fun κ ↦ κ < μ ∧ (x κ : ℕ) ≠ 0).Nonempty := by
    by_contra hemp
    exact h0 fun κ hκ ↦ by
      by_contra hκ0
      exact hemp ⟨κ, mem_filter.2 ⟨mem_univ _, hκ, hκ0⟩⟩
  set ν₀ := (univ.filter fun κ ↦ κ < μ ∧ (x κ : ℕ) ≠ 0).min' hne with hν₀
  have hν₀mem := (mem_filter.1 (min'_mem _ hne)).2
  rw [← hν₀] at hν₀mem
  obtain ⟨hν₀μ, hν₀0⟩ := hν₀mem
  have hbefore : ∀ κ < ν₀, (x κ : ℕ) = 0 := fun κ hκ ↦ by
    by_contra hκ0
    have := min'_le (univ.filter fun κ ↦ κ < μ ∧ (x κ : ℕ) ≠ 0) κ
      (mem_filter.2 ⟨mem_univ _, hκ.trans hν₀μ, hκ0⟩)
    rw [← hν₀] at this
    exact absurd hκ (not_lt.2 this)
  have hμν₀ : μ ≠ ν₀ := hν₀μ.ne'
  have hν₀s : ν₀ ∈ univ.filter (· < μ) := mem_filter.2 ⟨mem_univ _, hν₀μ⟩
  -- the site below
  set x' := boxPred ν₀ x with hx'
  have hx'ν₀ : (x' ν₀ : ℕ) = x ν₀ - 1 := by simp [hx', boxPred]
  have hx'κ : ∀ κ, κ ≠ ν₀ → x' κ = x κ := fun κ hκ ↦ by simp [hx', boxPred, hκ]
  have hx'mem : x' ∈ rectLinks n D μ := by
    refine mem_rectLinks.2 ⟨fun κ ↦ ?_, by rw [hx'κ μ hμν₀]; exact hxμ⟩
    by_cases hκ : κ = ν₀
    · subst hκ
      rw [hx'ν₀]
      exact (Nat.sub_le _ _).trans (hxD _)
    · rw [hx'κ κ hκ]
      exact hxD κ
  have hm' : ∑ κ ∈ univ.filter (· < μ), (x' κ : ℕ) < m := by
    rw [← hm]
    refine sum_lt_sum (fun κ _ ↦ ?_) ⟨ν₀, hν₀s, ?_⟩
    · by_cases hκ : κ = ν₀
      · subst hκ
        rw [hx'ν₀]
        exact Nat.sub_le _ _
      · rw [hx'κ κ hκ]
    · rw [hx'ν₀]
      omega
  -- the step: `A μ x = A μ x' + curl_{ν₀ μ}(x')`
  have hstep : A μ x = A μ x' + boxCurl A ν₀ μ x' := by
    have h1 : (x' ν₀ : ℕ) + 1 < n := by
      rw [hx'ν₀]
      have := (x ν₀).2
      omega
    have h2 : (x' μ : ℕ) + 1 < n := by
      rw [hx'κ μ hμν₀]
      exact lt_of_le_of_lt hxμ (hDn μ)
    have hup : update x' ν₀ ⟨x' ν₀ + 1, h1⟩ = x :=
      update_succ_boxPred (ν := ν₀) (y := x) (Nat.pos_of_ne_zero hν₀0)
    have ht₁ : A ν₀ x' = 0 := by
      refine hA ν₀ x' (mem_rectLinks.2 ⟨fun κ ↦ (mem_rectLinks.1 hx'mem).1 κ, ?_⟩)
        fun κ hκ ↦ ?_
      · rw [hx'ν₀]
        have := hxD ν₀
        omega
      · rw [hx'κ κ hκ.ne]
        exact hbefore κ hκ
    have ht₂ : A ν₀ (update x' μ ⟨x' μ + 1, h2⟩) = 0 := by
      refine hA ν₀ _ (mem_rectLinks.2 ⟨fun κ ↦ ?_, ?_⟩) fun κ hκ ↦ ?_
      · by_cases hκ : κ = μ
        · subst hκ
          simp only [update_self]
          rw [hx'κ _ hμν₀]
          exact hxμ
        · rw [update_of_ne hκ]
          exact (mem_rectLinks.1 hx'mem).1 κ
      · rw [update_of_ne hμν₀.symm, hx'ν₀]
        have := hxD ν₀
        omega
      · rw [update_of_ne (hκ.trans hν₀μ).ne, hx'κ κ hκ.ne]
        exact hbefore κ hκ
    rw [boxCurl, dite_eq_left ⟨h1, h2⟩, hup, ht₁, ht₂]
    abel
  -- the sum: the same terms, plus the plaquette below for `ν = ν₀`
  have hsum : ∑ ν ∈ univ.filter (· < μ), ∑ j ∈ Iio (x ν), boxCurl A ν μ (combSweep ν j x) =
      ∑ ν ∈ univ.filter (· < μ), ∑ j ∈ Iio (x' ν), boxCurl A ν μ (combSweep ν j x') +
        boxCurl A ν₀ μ x' := by
    rw [← sum_erase_add _ _ hν₀s, ← sum_erase_add (univ.filter (· < μ)) _ hν₀s, add_assoc]
    congr 1
    · refine sum_congr rfl fun ν hν ↦ ?_
      have hνν₀ := ne_of_mem_erase hν
      rw [hx'κ ν hνν₀]
      rcases lt_or_gt_of_ne hνν₀ with hlt | hgt
      · have : x ν = 0 := Fin.ext (by simpa using hbefore ν hlt)
        rw [this, Fin.Iio_zero_eq_empty, sum_empty, sum_empty]
      · refine sum_congr rfl fun j _ ↦ congrArg _ (funext fun κ ↦ ?_)
        simp only [combSweep]
        split_ifs with h₁ h₂
        · rfl
        · rfl
        · exact (hx'κ κ fun h ↦ h₁ (by rw [h]; exact hgt)).symm
    · have hpred : (x' ν₀ : ℕ) + 1 = x ν₀ := by
        rw [hx'ν₀]
        omega
      rw [Fin.Iio_eq_insert_of_val_add_one_eq hpred, sum_insert (by simp)]
      have hcs : ∀ j, combSweep ν₀ j x = combSweep ν₀ j x' := fun j ↦ funext fun κ ↦ by
        simp only [combSweep]
        split_ifs with h₁ h₂
        · rfl
        · rfl
        · exact (hx'κ κ h₂).symm
      have hlast : combSweep ν₀ (x' ν₀) x = x' := funext fun κ ↦ by
        simp only [combSweep]
        split_ifs with h₁ h₂
        · rw [hx'κ κ h₁.ne]
          exact (Fin.ext (by simpa using hbefore κ h₁)).symm
        · rw [h₂]
        · exact (hx'κ κ h₂).symm
      rw [hlast, add_comm]
      congr 1
      exact sum_congr rfl fun j _ ↦ by rw [hcs]
  rw [hsum, hstep, ih _ hm' x' hx'mem rfl]

end Identity

/-! ### Counting the links through a plaquette -/

section Count

omit [NeZero n] in
/-- At most `m + 1` sites of `Fin n` are at most `m`. -/
theorem card_filter_val_le_le (m : ℕ) :
    #(univ.filter fun a : Fin n ↦ (a : ℕ) ≤ m) ≤ m + 1 := by
  calc #(univ.filter fun a : Fin n ↦ (a : ℕ) ≤ m)
      ≤ #(range (m + 1)) := card_le_card_of_injOn (fun a ↦ (a : ℕ))
        (fun a ha ↦ by
          rw [mem_coe, mem_filter] at ha
          simpa using Nat.lt_succ_of_le ha.2)
        (fun a _ b _ h ↦ Fin.ext h)
    _ = m + 1 := card_range _

omit [NeZero n] in
/-- At most `m` sites of `Fin n` are in `(b, m]`. -/
theorem card_filter_lt_val_le_le (b m : ℕ) :
    #(univ.filter fun a : Fin n ↦ b < (a : ℕ) ∧ (a : ℕ) ≤ m) ≤ m := by
  calc #(univ.filter fun a : Fin n ↦ b < (a : ℕ) ∧ (a : ℕ) ≤ m)
      ≤ #(Ioc b m) := card_le_card_of_injOn (fun a ↦ (a : ℕ))
        (fun a ha ↦ by
          rw [mem_coe, mem_filter] at ha
          simpa using ha.2)
        (fun a _ b _ h ↦ Fin.ext h)
    _ = m - b := Nat.card_Ioc _ _
    _ ≤ m := Nat.sub_le _ _

/-- **Each plaquette is swept by few links** (the multiplicity in RS18 (13.7)): for `ν < μ`,
sides `D κ ≤ D₀` and `f ≥ 0`,
`∑_{x ∈ rectLinks D μ} ∑_{j < x ν} f(x^{(ν, j)})
  ≤ D₀ (D₀ + 1)^{d - 2} ∑_{y ∈ rectPlaquettes D ν μ} f y`. -/
theorem sum_sum_combSweep_le {D : ι → ℕ} {D₀ : ℕ} (hD : ∀ κ, D κ ≤ D₀) {ν μ : ι} (hνμ : ν < μ)
    (f : (ι → Fin n) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ x ∈ rectLinks n D μ, ∑ j ∈ Iio (x ν), f (combSweep ν j x) ≤
      (D₀ * (D₀ + 1) ^ (Fintype.card ι - 2) : ℕ) * ∑ y ∈ rectPlaquettes n D ν μ, f y := by
  classical
  set s := (rectLinks n D μ).sigma fun x ↦ Iio (x ν) with hs
  have hmaps : ∀ p ∈ s, combSweep ν p.2 p.1 ∈ rectPlaquettes n D ν μ := by
    rintro ⟨x, j⟩ hp
    obtain ⟨hx, hj⟩ := mem_sigma.1 hp
    dsimp only at hx hj
    obtain ⟨hxD, hxμ⟩ := mem_rectLinks.1 hx
    have hj' : (j : ℕ) < x ν := Fin.lt_def.1 (mem_Iio.1 hj)
    have hμ : combSweep ν j x μ = x μ := by
      simp [combSweep, not_lt.2 hνμ.le, hνμ.ne']
    have hνv : combSweep ν j x ν = j := by simp [combSweep]
    refine mem_rectPlaquettes.2 ⟨fun κ ↦ ?_, ?_, ?_⟩
    · simp only [combSweep]
      split_ifs with h₁ h₂
      · simp
      · rw [h₂]
        have := hxD ν
        omega
      · exact hxD κ
    · rw [hνv]
      have := hxD ν
      omega
    · rw [hμ]
      exact hxμ
  -- the fibre injects into the links with the later coordinates of `y`
  have hfib : ∀ y, #(s.filter fun p ↦ combSweep ν p.2 p.1 = y) ≤
      D₀ * (D₀ + 1) ^ (Fintype.card ι - 2) := by
    intro y
    let S : ∀ κ : ι, Finset (Fin n) := fun κ ↦
      if κ < ν then univ.filter fun a : Fin n ↦ (a : ℕ) ≤ D₀
      else if κ = ν then univ.filter fun a : Fin n ↦ (y ν : ℕ) < a ∧ (a : ℕ) ≤ D₀
      else {y κ}
    have hinj : #(s.filter fun p ↦ combSweep ν p.2 p.1 = y) ≤ #(Fintype.piFinset S) := by
      refine card_le_card_of_injOn (fun p ↦ p.1) (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_)
      · rw [mem_coe, mem_filter] at hp
        obtain ⟨hps, hpy⟩ := hp
        obtain ⟨hx, hj⟩ := mem_sigma.1 hps
        obtain ⟨hxD, -⟩ := mem_rectLinks.1 hx
        have hj' : (p.2 : ℕ) < p.1 ν := Fin.lt_def.1 (mem_Iio.1 hj)
        rw [mem_coe, Fintype.mem_piFinset]
        intro κ
        simp only [S]
        split_ifs with h₁ h₂
        · simpa using (hxD κ).trans (hD κ)
        · rw [h₂]
          have hyν : y ν = p.2 := by rw [← hpy]; simp [combSweep]
          simp only [mem_filter, mem_univ, true_and]
          rw [hyν]
          exact ⟨hj', (hxD ν).trans (hD ν)⟩
        · have : y κ = p.1 κ := by rw [← hpy]; simp [combSweep, h₁, h₂]
          simp [this]
      · rw [mem_coe, mem_filter] at hp hq
        have hp2 : combSweep ν p.2 p.1 ν = p.2 := by simp [combSweep]
        have hq2 : combSweep ν q.2 q.1 ν = q.2 := by simp [combSweep]
        have h2 : p.2 = q.2 := by rw [← hp2, ← hq2, hp.2, hq.2]
        exact Sigma.ext hpq (heq_of_eq h2)
    have hcard : #(univ.filter (· < ν)) ≤ Fintype.card ι - 2 := by
      have hdisj : Disjoint (univ.filter (· < ν)) {ν, μ} := by
        rw [disjoint_left]
        intro κ hκ hκ'
        have hκν := (mem_filter.1 hκ).2
        rcases mem_insert.1 hκ' with h | h
        · rw [h] at hκν
          exact lt_irrefl _ hκν
        · rw [mem_singleton] at h
          rw [h] at hκν
          exact lt_asymm hνμ hκν
      have hc := card_union_of_disjoint hdisj
      have hle : #(univ.filter (· < ν) ∪ {ν, μ}) ≤ Fintype.card ι := card_le_univ _
      rw [card_pair hνμ.ne] at hc
      omega
    refine hinj.trans ?_
    rw [Fintype.card_piFinset]
    calc ∏ κ, #(S κ)
        ≤ ∏ κ, (if κ < ν then D₀ + 1 else if κ = ν then D₀ else 1) := by
          refine prod_le_prod fun κ _ ↦ ?_
          simp only [S]
          split_ifs
          · exact card_filter_val_le_le D₀
          · exact card_filter_lt_val_le_le _ D₀
          · simp
      _ = (D₀ + 1) ^ #(univ.filter (· < ν)) * D₀ := by
          rw [prod_ite, prod_const, prod_ite_eq' (univ.filter fun κ ↦ ¬ κ < ν) ν]
          simp
      _ ≤ (D₀ + 1) ^ (Fintype.card ι - 2) * D₀ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) hcard)
      _ = D₀ * (D₀ + 1) ^ (Fintype.card ι - 2) := mul_comm _ _
  calc ∑ x ∈ rectLinks n D μ, ∑ j ∈ Iio (x ν), f (combSweep ν j x)
      = ∑ p ∈ s, f (combSweep ν p.2 p.1) := sum_sigma' _ _ _
    _ = ∑ y ∈ rectPlaquettes n D ν μ, ∑ p ∈ s with combSweep ν p.2 p.1 = y, f y :=
        (sum_fiberwise_of_maps_to' hmaps f).symm
    _ ≤ ∑ y ∈ rectPlaquettes n D ν μ, (D₀ * (D₀ + 1) ^ (Fintype.card ι - 2) : ℕ) * f y := by
        refine sum_le_sum fun y _ ↦ ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib y) (hf y)
    _ = _ := (mul_sum _ _ _).symm

end Count

/-! ### The inequality -/

section Inequality

variable [SeminormedAddCommGroup E] {D : ι → ℕ} {A : ι → (ι → Fin n) → E}

/-- **The Poincaré inequality on the comb-tree slice of a rectangle** (RS18 (13.7)): if `A`
vanishes on the comb tree of the rectangle `x ≤ D` and `D κ ≤ D₀ < n`, then
`∑_μ ∑_{x ∈ rectLinks D μ} ‖A μ x‖² ≤ (d - 1) D₀² (D₀ + 1)^{d - 2}
  ∑_μ ∑_{ν < μ} ∑_{y ∈ rectPlaquettes D ν μ} ‖boxCurl A ν μ y‖²`. -/
theorem sum_norm_sq_le_of_combTree {D₀ : ℕ} (hD : ∀ κ, D κ ≤ D₀) (hDn : ∀ κ, D κ < n)
    (hA : ∀ μ, ∀ x ∈ rectLinks n D μ, (∀ κ < μ, (x κ : ℕ) = 0) → A μ x = 0) :
    ∑ μ, ∑ x ∈ rectLinks n D μ, ‖A μ x‖ ^ 2 ≤
      ((Fintype.card ι - 1 : ℕ) * D₀ ^ 2 * (D₀ + 1) ^ (Fintype.card ι - 2) : ℕ) *
        ∑ μ, ∑ ν ∈ univ.filter (· < μ), ∑ y ∈ rectPlaquettes n D ν μ,
          ‖boxCurl A ν μ y‖ ^ 2 := by
  set d := Fintype.card ι
  -- the pointwise bound
  have hpt : ∀ μ, ∀ x ∈ rectLinks n D μ, ‖A μ x‖ ^ 2 ≤ ((d - 1 : ℕ) * D₀ : ℕ) *
      ∑ ν ∈ univ.filter (· < μ), ∑ j ∈ Iio (x ν), ‖boxCurl A ν μ (combSweep ν j x)‖ ^ 2 := by
    intro μ x hx
    obtain ⟨hxD, -⟩ := mem_rectLinks.1 hx
    rw [eq_sum_boxCurl_combSweep hDn hA μ x hx, sum_sigma', sum_sigma']
    set t := (univ.filter (· < μ)).sigma fun ν ↦ Iio (x ν)
    have hcard : #t ≤ (d - 1) * D₀ := by
      rw [card_sigma]
      calc ∑ ν ∈ univ.filter (· < μ), #(Iio (x ν))
          ≤ ∑ _ν ∈ univ.filter (· < μ), D₀ := sum_le_sum fun ν _ ↦ by
            rw [Fin.card_Iio]
            exact (hxD ν).trans (hD ν)
        _ = #(univ.filter (· < μ)) * D₀ := by rw [sum_const, smul_eq_mul]
        _ ≤ (d - 1) * D₀ := by
            gcongr
            have hsub : univ.filter (· < μ) ⊆ univ.erase μ := fun κ hκ ↦
              mem_erase.2 ⟨(mem_filter.1 hκ).2.ne, mem_univ _⟩
            exact (card_le_card hsub).trans
              (by rw [card_erase_of_mem (mem_univ _), card_univ])
    calc ‖∑ p ∈ t, boxCurl A p.1 μ (combSweep p.1 p.2 x)‖ ^ 2
        ≤ (∑ p ∈ t, ‖boxCurl A p.1 μ (combSweep p.1 p.2 x)‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ #t * ∑ p ∈ t, ‖boxCurl A p.1 μ (combSweep p.1 p.2 x)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ ((d - 1 : ℕ) * D₀ : ℕ) * ∑ p ∈ t, ‖boxCurl A p.1 μ (combSweep p.1 p.2 x)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  calc ∑ μ, ∑ x ∈ rectLinks n D μ, ‖A μ x‖ ^ 2
      ≤ ∑ μ, ∑ x ∈ rectLinks n D μ, ((d - 1 : ℕ) * D₀ : ℕ) *
          ∑ ν ∈ univ.filter (· < μ), ∑ j ∈ Iio (x ν),
            ‖boxCurl A ν μ (combSweep ν j x)‖ ^ 2 :=
        sum_le_sum fun μ _ ↦ sum_le_sum fun x hx ↦ hpt μ x hx
    _ = ((d - 1 : ℕ) * D₀ : ℕ) * ∑ μ, ∑ ν ∈ univ.filter (· < μ),
          ∑ x ∈ rectLinks n D μ, ∑ j ∈ Iio (x ν), ‖boxCurl A ν μ (combSweep ν j x)‖ ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [← mul_sum, sum_comm]
    _ ≤ ((d - 1 : ℕ) * D₀ : ℕ) * ∑ μ, ∑ ν ∈ univ.filter (· < μ),
          (D₀ * (D₀ + 1) ^ (d - 2) : ℕ) *
            ∑ y ∈ rectPlaquettes n D ν μ, ‖boxCurl A ν μ y‖ ^ 2 := by
        gcongr with μ _ ν hν
        exact sum_sum_combSweep_le hD (mem_filter.1 hν).2 (fun y ↦ ‖boxCurl A ν μ y‖ ^ 2)
          fun _ ↦ by positivity
    _ = ((d - 1 : ℕ) * D₀ ^ 2 * (D₀ + 1) ^ (d - 2) : ℕ) *
          ∑ μ, ∑ ν ∈ univ.filter (· < μ), ∑ y ∈ rectPlaquettes n D ν μ,
            ‖boxCurl A ν μ y‖ ^ 2 := by
        simp only [← mul_sum]
        push_cast
        ring

/-- **The constant in dimension four** (RS18 (13.9)): `3 D² (D + 1)² ≤ 4 D⁵` for `D ≥ 2`. -/
theorem three_mul_sq_mul_add_one_sq_le {D : ℝ} (hD : 2 ≤ D) :
    3 * D ^ 2 * (D + 1) ^ 2 ≤ 4 * D ^ 5 := by
  have ht : 0 ≤ D - 2 := sub_nonneg.2 hD
  have h : 3 * (D + 1) ^ 2 ≤ 4 * D ^ 3 := by
    nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht]
  calc 3 * D ^ 2 * (D + 1) ^ 2 = D ^ 2 * (3 * (D + 1) ^ 2) := by ring
    _ ≤ D ^ 2 * (4 * D ^ 3) := mul_le_mul_of_nonneg_left h (sq_nonneg D)
    _ = 4 * D ^ 5 := by ring

/-- **CMP 122 (1989) 355, (1.8), in dimension four**: on a rectangle with sides `D κ ≤ 100 M`,
`M ≥ 1`, in the axial (comb-tree) gauge,
`∑_b ‖A_b‖² ≤ 4 (100 M)⁵ ∑_p ‖(∂A)_p‖²`. -/
theorem sum_norm_sq_le_four_mul_pow_five_of_combTree (hι : Fintype.card ι = 4) {M : ℕ}
    (hM : 1 ≤ M) (hD : ∀ κ, D κ ≤ 100 * M) (hDn : ∀ κ, D κ < n)
    (hA : ∀ μ, ∀ x ∈ rectLinks n D μ, (∀ κ < μ, (x κ : ℕ) = 0) → A μ x = 0) :
    ∑ μ, ∑ x ∈ rectLinks n D μ, ‖A μ x‖ ^ 2 ≤
      4 * (100 * M : ℝ) ^ 5 *
        ∑ μ, ∑ ν ∈ univ.filter (· < μ), ∑ y ∈ rectPlaquettes n D ν μ,
          ‖boxCurl A ν μ y‖ ^ 2 := by
  refine (sum_norm_sq_le_of_combTree hD hDn hA).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity))
  rw [hι]
  have h2 : (2 : ℝ) ≤ 100 * M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have h := three_mul_sq_mul_add_one_sq_le h2
  have e : (((4 - 1 : ℕ) * (100 * M) ^ 2 * (100 * M + 1) ^ (4 - 2) : ℕ) : ℝ) =
      3 * (100 * (M : ℝ)) ^ 2 * (100 * (M : ℝ) + 1) ^ 2 := by
    rw [show (4 : ℕ) - 1 = 3 from rfl, show (4 : ℕ) - 2 = 2 from rfl]
    push_cast
    ring
  rw [e]
  exact h

/-- `(D + 1)^k ≤ 3 D^k` for `k ≤ D` (from `(1 + 1/D)^D ≤ e < 3`). -/
theorem add_one_pow_le_three_mul_pow {D : ℝ} (hD : 0 < D) {k : ℕ} (hk : (k : ℝ) ≤ D) :
    (D + 1) ^ k ≤ 3 * D ^ k := by
  have h1 : D + 1 = D * (1 + 1 / D) := by field_simp
  have h2 : (1 + 1 / D) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / D) ^ k ≤ Real.exp (1 / D) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / D)]) k
      _ = Real.exp (k / D) := by rw [← Real.exp_nat_mul, mul_one_div]
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 ((div_le_one hD).2 hk)
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  rw [h1, mul_pow, mul_comm (D ^ k)]
  gcongr
  exact h2.trans h3

/-- **CMP 122 (1989) 355, (1.8), in dimension `d`**: on a rectangle with sides `D κ ≤ D₀`,
`3 ≤ D₀` and `d ≤ D₀ + 2`, in the axial (comb-tree) gauge,
`∑_b ‖A_b‖² ≤ d D₀^{d + 1} ∑_p ‖(∂A)_p‖²` (Bałaban's `d (100 M)^{d+1}` at `D₀ = 100 M`). -/
theorem sum_norm_sq_le_card_mul_pow_of_combTree {D₀ : ℕ} (hD₀ : 3 ≤ D₀)
    (hd : Fintype.card ι ≤ D₀ + 2) (hD : ∀ κ, D κ ≤ D₀) (hDn : ∀ κ, D κ < n)
    (hA : ∀ μ, ∀ x ∈ rectLinks n D μ, (∀ κ < μ, (x κ : ℕ) = 0) → A μ x = 0) :
    ∑ μ, ∑ x ∈ rectLinks n D μ, ‖A μ x‖ ^ 2 ≤
      (Fintype.card ι * (D₀ : ℝ) ^ (Fintype.card ι + 1)) *
        ∑ μ, ∑ ν ∈ univ.filter (· < μ), ∑ y ∈ rectPlaquettes n D ν μ,
          ‖boxCurl A ν μ y‖ ^ 2 := by
  refine (sum_norm_sq_le_of_combTree hD hDn hA).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity))
  set d := Fintype.card ι
  have hD0 : (0 : ℝ) < D₀ := by exact_mod_cast (by omega : 0 < D₀)
  have hD3 : (3 : ℝ) ≤ D₀ := by exact_mod_cast hD₀
  push_cast
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · have h : d - 1 = 0 := by omega
    rw [h, Nat.cast_zero, zero_mul, zero_mul]
    positivity
  · have hk : ((d - 2 : ℕ) : ℝ) ≤ D₀ := by exact_mod_cast (by omega : d - 2 ≤ D₀)
    have hpow := add_one_pow_le_three_mul_pow hD0 hk
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have hexp : d + 1 = (d - 2) + 3 := by omega
    have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hdD : 3 * ((d : ℝ) - 1) ≤ d * D₀ := by
      nlinarith [mul_le_mul_of_nonneg_left hD3 (by linarith : (0 : ℝ) ≤ d)]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    rw [hcast, hexp, pow_add (D₀ : ℝ) (d - 2) 3]
    calc ((d : ℝ) - 1) * (D₀ : ℝ) ^ 2 * ((D₀ : ℝ) + 1) ^ (d - 2)
        ≤ ((d : ℝ) - 1) * (D₀ : ℝ) ^ 2 * (3 * (D₀ : ℝ) ^ (d - 2)) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hd1 (sq_nonneg _))
      _ = (3 * ((d : ℝ) - 1)) * ((D₀ : ℝ) ^ 2 * (D₀ : ℝ) ^ (d - 2)) := by ring
      _ ≤ (d * D₀) * ((D₀ : ℝ) ^ 2 * (D₀ : ℝ) ^ (d - 2)) :=
          mul_le_mul_of_nonneg_right hdD (by positivity)
      _ = d * ((D₀ : ℝ) ^ (d - 2) * (D₀ : ℝ) ^ 3) := by ring

end Inequality
