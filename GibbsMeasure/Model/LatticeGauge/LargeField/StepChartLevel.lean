/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningKernel

/-!
# One level of the composite of averaging steps, in the kernel-bound form

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985) 17, §D,
(128)–(132), (139)–(142): the per-level lemmas of the induction for Propositions 4–5, for a map
`T` from the fine fields of the torus `(ℤ/LM)^d` to the coarse ones whose linear part
`P = T′(0)` satisfies the KERNEL BOUND of (139) (lane BAL-P4, Coordinator Ruling 8 item 4):
`‖P w c‖ ≤ (Q ‖w‖)(c) + ε (Q″ ‖w‖)(c)` with a parameter `ε ≥ 0`, `Q` the line sums of (125)
(`L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} w(x + t e_μ, μ)`, the expression of (s2) of `IsStepChart`) and
`Q″ = L^{-d} 1[B(c₋) ∪ B(c₊)]` of (140) (`LargeField.doubleBlockLinks`). For a normalised step
at the flat background the bound holds with `ε = 0` (`IsStepChart.norm_fderiv_zero_apply_le`,
from (s2)); at a regular background it is the print's (139), `ε = C₁′ L² α₀`, owed with T2′.
At the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed.

* `sum_sum_sum_norm_lineSum_eq` — **the column sums of the line sums**: every fine link carries
  `L` terms of the line sums, `∑_c ∑_{x ∈ B(c₋)} ∑_{t < L} ‖w(x + t e_μ, μ)‖ = L ∑_l ‖w l‖`, so the
  column sum of `Q` is `L^{1-d}`.
* `sum_sum_norm_doubleBlockLinks_le` — **a fine link lies in the double block of at most `2d`
  coarse links** (the count behind (142)): `∑_c ∑_{l ∈ B(c₋) ∪ B(c₊)} ‖w l‖ ≤ 2 d ∑_l ‖w l‖`.
* `norm_le_of_lineSumKernelBound`, `sum_norm_le_of_lineSumKernelBound` — a coarse field `v`
  dominated by the kernel bound of a fine field `w` has `‖v‖ ≤ (L + 2 d ε) ‖w‖` (sup norm) and
  `∑_c ‖v c‖ ≤ L^{-d} (L + 2 d ε) ∑_l ‖w l‖` (column sums).
* `norm_sub_le_of_lineSumKernelBound` — **T2-1 for one level** ((128), (132)): for `T`
  holomorphic and bounded by `B` on the ball of radius `r` with `T 0 = 0` and the kernel bound,
  `‖T a − P b‖ ≤ (L + 2 d ε) ‖a − b‖ + (8 B / r²) x²` when `‖a‖ ≤ x ≤ r / 4`; at `b = 0`,
  `norm_apply_le_of_lineSumKernelBound`: `‖T a‖ ≤ (L + 2 d ε) ‖a‖ + (8 B / r²) x²`.
* `IsStepChart.norm_fderiv_zero_apply_le` — the kernel bound with `ε = 0` for a normalised step
  at the flat background (from (s2)).
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι : Type*} [Fintype ι]

/-! ### The column sums of the kernels `Q` and `Q″` -/

section Count

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A sum over the links is the sum over the directions of the sums over the sites. -/
theorem sum_latticeLink_eq_sum_dir_sum_site {X R : Type*} [Fintype X] [AddCommMonoid R]
    (f : LatticeLink X ι → R) : ∑ l, f l = ∑ μ : ι, ∑ x : X, f ⟨x, μ⟩ := by
  rw [← LatticeLink.equivProd.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- **The column sums of the line sums** (CMP 98 (125)): every fine link carries `L` terms of the
line sums `∑_{x ∈ B(c₋)} ∑_{t < L} w(x + t e_μ, μ)` of the coarse links, so
`∑_c ∑_{x ∈ B(c₋)} ∑_{t < L} ‖w(x + t e_μ, μ)‖ = L ∑_l ‖w l‖` (the column sum of `Q` is
`L^{1-d}`). -/
theorem sum_sum_sum_norm_lineSum_eq [DecidableEq ι] {L M : ℕ} [NeZero L] [NeZero M]
    (w : LatticeLink (ι → ZMod (L * M)) ι → E) :
    ∑ c : LatticeLink (ι → ZMod M) ι,
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ =
      L * ∑ l, ‖w l‖ := by
  have hfib (g : (ι → ZMod (L * M)) → ℝ) :
      ∑ y : ι → ZMod M, ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = y), g x =
        ∑ x, g x := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have h (μ : ι) (t : ℕ) : ∑ x : ι → ZMod (L * M), ‖w ⟨x + t • Pi.single μ 1, μ⟩‖ =
      ∑ x : ι → ZMod (L * M), ‖w ⟨x, μ⟩‖ :=
    Fintype.sum_equiv (Equiv.addRight (t • Pi.single μ 1)) _ _ fun _ ↦ rfl
  rw [sum_latticeLink_eq_sum_dir_sum_site, sum_latticeLink_eq_sum_dir_sum_site, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  dsimp only
  first
    | rw [hfib (fun x ↦ ∑ t ∈ range L, ‖w ⟨x + t • Pi.single μ 1, μ⟩‖)]
    | simp only [hfib]
  rw [Finset.sum_comm]
  simp only [h]
  rw [sum_const, card_range, nsmul_eq_mul]

/-- **A fine link lies in the double block of at most `2d` coarse links** (CMP 98 (140), the
count behind (142)): `∑_c ∑_{l ∈ B(c₋) ∪ B(c₊)} ‖w l‖ ≤ 2 d ∑_l ‖w l‖`, so the column sum of
`Q″` is at most `2 d L^{-d}`. -/
theorem sum_sum_norm_doubleBlockLinks_le [LinearOrder ι] {L M : ℕ} [NeZero L] [NeZero M]
    (w : LatticeLink (ι → ZMod (L * M)) ι → E) :
    ∑ c : LatticeLink (ι → ZMod M) ι, ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ ≤
      2 * Fintype.card ι * ∑ l, ‖w l‖ := by
  classical
  rw [Finset.sum_comm' (s := univ) (t := fun c ↦ LargeField.doubleBlockLinks L M c)
    (t' := univ) (s' := fun l ↦ univ.filter fun c ↦ l ∈ LargeField.doubleBlockLinks L M c)
    (fun c l ↦ by simp), Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hsub : (univ.filter fun c : LatticeLink (ι → ZMod M) ι ↦
      l ∈ LargeField.doubleBlockLinks L M c) ⊆
      univ.filter fun c : LatticeLink (ι → ZMod M) ι ↦ torusBlockIndex L M l.site = c.site ∨
        torusBlockIndex L M l.site = c.site + Pi.single c.dir 1 := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact (LargeField.mem_doubleBlockLinks.1 hc).1
  exact_mod_cast (card_le_card hsub).trans
    (LargeField.card_filter_eq_site_or_eq_site_add_le (torusBlockIndex L M l.site))

end Count

/-! ### The kernel bound -/

section KernelBound

variable [LinearOrder ι] {L M : ℕ} [NeZero L] [NeZero M]

/-- **The kernel bound gives the operator bound in the sup norm**: a coarse field `v` with
`‖v c‖ ≤ (Q ‖w‖)(c) + ε (Q″ ‖w‖)(c)` (CMP 98 (139)–(140)) has `‖v‖ ≤ (L + 2 d ε) ‖w‖` (a block
has `L^d` sites, a double block at most `2 d L^d` links). -/
theorem norm_le_of_lineSumKernelBound {E : Type*} [SeminormedAddCommGroup E] {ε : ℝ}
    (hε : 0 ≤ ε) {w : LatticeLink (ι → ZMod (L * M)) ι → E} {v : LatticeLink (ι → ZMod M) ι → E}
    (hv : ∀ c, ‖v c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
      ε * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖)) :
    ‖v‖ ≤ (L + 2 * Fintype.card ι * ε) * ‖w‖ := by
  classical
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos hL _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ (hv c).trans ?_
  have h1 : ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
      ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ ≤
        (L : ℝ) ^ Fintype.card ι * (L * ‖w‖) := by
    calc ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖
        ≤ ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
            ∑ _t ∈ range L, ‖w‖ :=
          sum_le_sum fun x _ ↦ sum_le_sum fun t _ ↦ norm_le_pi_norm w _
      _ = (L : ℝ) ^ Fintype.card ι * (L * ‖w‖) := by
          rw [sum_const, sum_const, card_range,
            LargeField.card_filter_torusBlockIndex_eq_pow L c.site]
          simp only [nsmul_eq_mul, Nat.cast_pow]
  have hsub : LargeField.doubleBlockLinks L M c ⊆
      univ.filter fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
        torusBlockIndex L M l.site = c.site ∨
          torusBlockIndex L M l.site = c.site + Pi.single c.dir 1 := by
    intro l hl
    simp only [mem_filter, mem_univ, true_and]
    exact (LargeField.mem_doubleBlockLinks.1 hl).1
  have hcard := (card_le_card hsub).trans
    (LargeField.card_filter_torusBlockIndex_site_le L c.site (c.site + Pi.single c.dir 1))
  have h2 : ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ ≤
      (L : ℝ) ^ Fintype.card ι * (2 * Fintype.card ι * ‖w‖) := by
    calc ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖
        ≤ ∑ _l ∈ LargeField.doubleBlockLinks L M c, ‖w‖ :=
          sum_le_sum fun l _ ↦ norm_le_pi_norm w l
      _ = ((LargeField.doubleBlockLinks L M c).card : ℝ) * ‖w‖ := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((2 * L ^ Fintype.card ι * Fintype.card ι : ℕ) : ℝ) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (norm_nonneg _)
      _ = (L : ℝ) ^ Fintype.card ι * (2 * Fintype.card ι * ‖w‖) := by push_cast; ring
  have hinv : 0 ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ := inv_nonneg.2 hLd.le
  calc ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
      ε * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖)
      ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ * ((L : ℝ) ^ Fintype.card ι * (L * ‖w‖)) +
        ε * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ((L : ℝ) ^ Fintype.card ι * (2 * Fintype.card ι * ‖w‖))) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hinv)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hinv) hε)
    _ = (L + 2 * Fintype.card ι * ε) * ‖w‖ := by
        rw [inv_mul_cancel_left₀ hLd.ne', inv_mul_cancel_left₀ hLd.ne']
        ring

/-- **The kernel bound gives the column sums** (CMP 98 (139)–(140), (125)): a coarse field `v`
with `‖v c‖ ≤ (Q ‖w‖)(c) + ε (Q″ ‖w‖)(c)` has `∑_c ‖v c‖ ≤ L^{-d} (L + 2 d ε) ∑_l ‖w l‖`
(`sum_sum_sum_norm_lineSum_eq`, `sum_sum_norm_doubleBlockLinks_le`). -/
theorem sum_norm_le_of_lineSumKernelBound {E : Type*} [SeminormedAddCommGroup E] {ε : ℝ}
    (hε : 0 ≤ ε) {w : LatticeLink (ι → ZMod (L * M)) ι → E} {v : LatticeLink (ι → ZMod M) ι → E}
    (hv : ∀ c, ‖v c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
      ε * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖)) :
    ∑ c, ‖v c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L + 2 * Fintype.card ι * ε) * ∑ l, ‖w l‖ := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hinv : 0 ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ := inv_nonneg.2 (pow_pos hL _).le
  have h1 := sum_sum_sum_norm_lineSum_eq (L := L) (M := M) w
  have h2 := sum_sum_norm_doubleBlockLinks_le (L := L) (M := M) w
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hε hinv)
  calc ∑ c, ‖v c‖
      ≤ ∑ c : LatticeLink (ι → ZMod M) ι, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
            ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
        ε * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖)) := sum_le_sum fun c _ ↦ hv c
    _ = ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L * ∑ l, ‖w l‖) + ε * ((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ c : LatticeLink (ι → ZMod M) ι, ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ := by
        simp only [sum_add_distrib, ← Finset.mul_sum, h1]
        ring
    _ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L + 2 * Fintype.card ι * ε) * ∑ l, ‖w l‖ := by
        nlinarith [h3]

/-- **T2-1 for one level, in the kernel-bound form** (CMP 98 (128), (132); the per-level step of
(130)–(131)): let `T` be holomorphic on the ball of radius `r` of the fine fields, bounded by `B`
there, with `T 0 = 0`, and let its linear part `P = T′(0)` satisfy the kernel bound
`‖P w c‖ ≤ (Q ‖w‖)(c) + ε (Q″ ‖w‖)(c)`. For `‖a‖ ≤ x ≤ r / 4` and every fine field `b`,
`‖T a − P b‖ ≤ (L + 2 d ε) ‖a − b‖ + (8 B / r²) x²`. With `b = 0` this is the growth of the
composite, with `b` the linear composite it is the closeness (130). -/
theorem norm_sub_le_of_lineSumKernelBound {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A]
    {T : (LatticeLink (ι → ZMod (L * M)) ι → A) → LatticeLink (ι → ZMod M) ι → A} {r B ε : ℝ}
    (hr : 0 < r) (han : AnalyticOnNhd ℂ T (ball 0 r)) (hB : ∀ z ∈ ball 0 r, ‖T z‖ ≤ B)
    (h0 : T 0 = 0) (hε : 0 ≤ ε)
    (hP : ∀ w c, ‖fderiv ℂ T 0 w c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
      ε * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖))
    {a b : LatticeLink (ι → ZMod (L * M)) ι → A} {x : ℝ} (ha : ‖a‖ ≤ x) (hx : x ≤ r / 4) :
    ‖T a - fderiv ℂ T 0 b‖ ≤ (L + 2 * Fintype.card ι * ε) * ‖a - b‖ + 8 * B / r ^ 2 * x ^ 2 := by
  have hx0 : 0 ≤ x := (norm_nonneg _).trans ha
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr hB
  have h1 := norm_sub_sub_fderiv_zero_le hr han hB hx ha
    (by rw [norm_zero]; exact hx0 : ‖(0 : LatticeLink (ι → ZMod (L * M)) ι → A)‖ ≤ x)
  rw [h0, sub_zero, sub_zero] at h1
  have h2 := norm_le_of_lineSumKernelBound hε (hP (a - b))
  have e : T a - fderiv ℂ T 0 b = (T a - fderiv ℂ T 0 a) + fderiv ℂ T 0 (a - b) := by
    rw [map_sub]
    abel
  have hK : 0 ≤ 8 * B / r ^ 2 * x := mul_nonneg (div_nonneg (by linarith) (by positivity)) hx0
  have h3 : 8 * B / r ^ 2 * x * ‖a‖ ≤ 8 * B / r ^ 2 * x ^ 2 :=
    calc 8 * B / r ^ 2 * x * ‖a‖ ≤ 8 * B / r ^ 2 * x * x := mul_le_mul_of_nonneg_left ha hK
      _ = 8 * B / r ^ 2 * x ^ 2 := by ring
  rw [e]
  calc ‖T a - fderiv ℂ T 0 a + fderiv ℂ T 0 (a - b)‖
      ≤ ‖T a - fderiv ℂ T 0 a‖ + ‖fderiv ℂ T 0 (a - b)‖ := norm_add_le _ _
    _ ≤ 8 * B / r ^ 2 * x * ‖a‖ + (L + 2 * Fintype.card ι * ε) * ‖a - b‖ := add_le_add h1 h2
    _ ≤ (L + 2 * Fintype.card ι * ε) * ‖a - b‖ + 8 * B / r ^ 2 * x ^ 2 := by linarith

/-- **T2-1 for one level, the growth** (`b = 0` in `norm_sub_le_of_lineSumKernelBound`):
`‖T a‖ ≤ (L + 2 d ε) ‖a‖ + (8 B / r²) x²` when `‖a‖ ≤ x ≤ r / 4`. -/
theorem norm_apply_le_of_lineSumKernelBound {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A]
    {T : (LatticeLink (ι → ZMod (L * M)) ι → A) → LatticeLink (ι → ZMod M) ι → A} {r B ε : ℝ}
    (hr : 0 < r) (han : AnalyticOnNhd ℂ T (ball 0 r)) (hB : ∀ z ∈ ball 0 r, ‖T z‖ ≤ B)
    (h0 : T 0 = 0) (hε : 0 ≤ ε)
    (hP : ∀ w c, ‖fderiv ℂ T 0 w c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
      ε * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖))
    {a : LatticeLink (ι → ZMod (L * M)) ι → A} {x : ℝ} (ha : ‖a‖ ≤ x) (hx : x ≤ r / 4) :
    ‖T a‖ ≤ (L + 2 * Fintype.card ι * ε) * ‖a‖ + 8 * B / r ^ 2 * x ^ 2 := by
  have h := norm_sub_le_of_lineSumKernelBound hr han hB h0 hε hP (b := 0) ha hx
  rwa [_root_.map_zero, sub_zero, sub_zero] at h

end KernelBound

/-! ### The flat instance -/

namespace IsStepChart

variable {A : Type*} [CStarAlgebra A] [LinearOrder ι] {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- **The kernel bound at the flat background with `ε = 0`** (CMP 98 (139) at `V₀ = 1`, where
`Q″(V₀) = 0`): for a normalised step, by (s2), `‖T′(0) w c‖ ≤ (Q ‖w‖)(c) + 0 · (Q″ ‖w‖)(c)`. -/
theorem norm_fderiv_zero_apply_le (hS : IsStepChart L M₀ S r B) {M : ℕ} [NeZero M] (hM : M₀ ≤ M)
    (w : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) :
    ‖fderiv ℂ (stepChart S M) 0 w c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
      0 * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖) := by
  rw [zero_mul, add_zero]
  change ‖fderiv ℂ (fun (w : LatticeLink (ι → ZMod (L * M)) ι → A)
      (c' : LatticeLink (ι → ZMod M) ι) ↦ -(I • localLog ℂ A (S M (expField w) c' : A))) 0 w c‖ ≤ _
  rw [hS.fderiv_zero M hM w c, norm_smul, norm_inv, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun x _ ↦ norm_sum_le _ _)) (by positivity)

end IsStepChart

end LatticeGauge
