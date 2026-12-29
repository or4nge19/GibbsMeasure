/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockPartition
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincare

/-!
# The flat slice of `1`-forms modulo the gauge directions with vanishing block sums

On the torus `(ℤ/n)^ι` with the blocks of side `b = L ^ k`, `b ∣ n`, a field `λ` with vanishing
block sums is a gauge direction of the space `N(Q')` of T. Bałaban, CMP 99 (1985), 389, (3.21) at
`U = 1`, one level. This file proves the ingredients of the **slice** `hP` of
`Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect` for the multiscale `1`-form coercivity
(Theorem 3.3):

* **the cell Poincaré inequality** for vanishing block sums
  (`sum_norm_sq_le_of_sum_block_eq_zero`): `∑_{B(c)} ‖f‖² ≤ (d / 2) b² ∑_{bonds of B(c)} ‖∇ f‖²`;
* **the gluing of local potentials** (`exists_sum_block_eq_zero_and_sum_norm_sub_grad_sq_le`):
  local fields `λ_c` with vanishing block sums on the `3^d` blocks around `c` glue, by the bumps
  of `GibbsMeasure.Model.LatticeGauge.BlockPartition` and the interpolation of block sums of
  `GibbsMeasure.Model.LatticeGauge.BlockInterpolation`, to a field `Λ` with vanishing block sums
  everywhere and `‖A - ∇ Λ‖² ≤ K ∑_c ‖A - ∇ λ_c‖²_{near c}`.

Flat (`U = 1`) and one level.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The uniform geometry: every domain is the whole torus. -/
local notation "Ωᵤ" => fun _ : ℕ ↦ (univ : Finset (ι → ZMod n))

/-! ### The cell Poincaré inequality -/

section Cell

/-- **Sums over a block are sums over its box** (uniform geometry). -/
theorem sum_filter_blockCorner_eq_sum_cornerBoxSite {M : Type*} [AddCommMonoid M] {L k : ℕ}
    (hL : 0 < L) (hLn : L ^ k ∣ n) {c : ι → ZMod n} (hc : blockCorner L k c = c)
    (g : (ι → ZMod n) → M) :
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c), g x =
      ∑ i : ι → Fin (L ^ k), g (cornerBoxSite c i) := by
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) (k := k) (Nat.one_le_iff_ne_zero.2
    hL.ne') hLn
  have hc' : layerCorner L k Ωᵤ c = c := by rw [layerCorner_const_univ, hc]
  have h := sum_filter_layerCorner_eq hL hLn hgeom.nested hgeom.block hc' g
  simp only [layerCorner_const_univ] at h
  rw [h]
  have hk : L ^ layer k Ωᵤ c = L ^ k := by rw [layer_const_univ]
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ finCongr hk) _ _ fun i ↦ rfl

omit [Fintype ι] [DecidableEq ι] in
theorem blockCorner_cornerBoxSite {L k : ℕ} (hL : 0 < L) (hLn : L ^ k ∣ n) {c : ι → ZMod n}
    (hc : blockCorner L k c = c) (i : ι → Fin (L ^ k)) :
    blockCorner L k (cornerBoxSite c i) = c := by
  have hb : 0 < L ^ k := pow_pos hL k
  funext μ
  have hcμ : (c μ).val = (c μ).val / L ^ k * L ^ k := by
    have := congrArg ZMod.val (congrFun hc μ)
    rw [val_blockCorner] at this
    exact this.symm
  have hmul : L ^ k ∣ (c μ).val := ⟨(c μ).val / L ^ k, by rw [mul_comm]; exact hcμ⟩
  have hle : (c μ).val + L ^ k ≤ n := by
    obtain ⟨q, hq⟩ := hmul
    obtain ⟨N, hN⟩ := hLn
    have hlt := ZMod.val_lt (c μ)
    rw [hq, hN] at hlt ⊢
    have : q < N := lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
    nlinarith
  have hi : (i μ : ℕ) < L ^ k := (i μ).2
  have hval : (c μ + ((i μ : ℕ) : ZMod n)).val = (c μ).val + i μ := by
    rw [ZMod.val_add_of_lt, ZMod.val_natCast_of_lt (by omega)]
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  have hdiv : ((c μ).val + i μ) / L ^ k = (c μ).val / L ^ k := by
    obtain ⟨q, hq⟩ := hmul
    rw [hq, Nat.mul_div_cancel_left _ hb, mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hb,
      Nat.div_eq_of_lt hi, zero_add]
  have : (cornerBoxSite c i) μ = c μ + ((i μ : ℕ) : ZMod n) := rfl
  rw [blockCorner_apply_eq_lineCorner, this, lineCorner, hval, hdiv, ← hcμ, ZMod.natCast_zmod_val]

/-- **The cell Poincaré inequality for vanishing block sums**: if `∑_{B(c)} f = 0`, then
`∑_{B(c)} ‖f‖² ≤ (d / 2) b² ∑_μ ∑_{x, x + e μ ∈ B(c)} ‖f (x + e μ) - f x‖²`, `b = L ^ k`. -/
theorem sum_norm_sq_le_of_sum_block_eq_zero {L k : ℕ} (hL : 0 < L) (hLn : L ^ k ∣ n)
    {c : ι → ZMod n} (hc : blockCorner L k c = c) {f : (ι → ZMod n) → E}
    (hf : ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c), f x = 0) :
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c), ‖f x‖ ^ 2 ≤
      Fintype.card ι / 2 * ((L ^ k : ℕ) : ℝ) ^ 2 * ∑ μ, ∑ x,
        (if blockCorner L k x = c ∧ blockCorner L k (x + Pi.single μ 1) = c then
          ‖f (x + Pi.single μ 1) - f x‖ ^ 2 else 0) := by
  have : NeZero (L ^ k) := ⟨(pow_pos hL k).ne'⟩
  have hF0 : ∑ i : ι → Fin (L ^ k), f (cornerBoxSite c i) = 0 := by
    rw [← hf, sum_filter_blockCorner_eq_sum_cornerBoxSite hL hLn hc]
  have hP := sum_norm_sub_mean_sq_le_boxEnergy (fun i : ι → Fin (L ^ k) ↦ f (cornerBoxSite c i))
  rw [hF0, smul_zero] at hP
  simp only [sub_zero] at hP
  have hbox : ∀ μ, boxEnergy μ (fun i : ι → Fin (L ^ k) ↦ f (cornerBoxSite c i)) ≤
      ∑ x, (if blockCorner L k x = c ∧ blockCorner L k (x + Pi.single μ 1) = c then
        ‖f (x + Pi.single μ 1) - f x‖ ^ 2 else 0) := by
    intro μ
    have hfilt : ∑ x, (if blockCorner L k x = c ∧ blockCorner L k (x + Pi.single μ 1) = c then
        ‖f (x + Pi.single μ 1) - f x‖ ^ 2 else 0) =
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c),
          (if blockCorner L k (x + Pi.single μ 1) = c then
            ‖f (x + Pi.single μ 1) - f x‖ ^ 2 else 0) := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : blockCorner L k x = c <;> simp [hx]
    rw [hfilt, sum_filter_blockCorner_eq_sum_cornerBoxSite hL hLn hc, boxEnergy]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases h1 : (i μ : ℕ) + 1 < L ^ k
    · have h2 : blockCorner L k (cornerBoxSite c i + Pi.single μ 1) = c := by
        rw [← cornerBoxSite_update c i h1]
        exact blockCorner_cornerBoxSite hL hLn hc _
      rw [dite_eq_left_of_eq_true (eq_true h1), ite_eq_left h2, cornerBoxSite_update c i h1]
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      split_ifs <;> positivity
  rw [sum_filter_blockCorner_eq_sum_cornerBoxSite hL hLn hc]
  refine hP.trans ?_
  gcongr with μ
  exact hbox μ

end Cell

/-! ### Auxiliary bounds for the gluing -/

section GlueAux

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
/-- **Cauchy–Schwarz with signed weights**:
`‖∑ a_c v_c‖² ≤ (∑ |a_c|) (∑ |a_c| ‖v_c‖²)`. -/
theorem norm_sum_smul_sq_le {α : Type*} (s : Finset α) (a : α → ℝ) (v : α → E) :
    ‖∑ c ∈ s, a c • v c‖ ^ 2 ≤ (∑ c ∈ s, |a c|) * ∑ c ∈ s, |a c| * ‖v c‖ ^ 2 := by
  have h1 : ‖∑ c ∈ s, a c • v c‖ ≤ ∑ c ∈ s, √|a c| * (√|a c| * ‖v c‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun c _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
  have h2 := sum_mul_sq_le_sq_mul_sq s (fun c ↦ √|a c|) (fun c ↦ √|a c| * ‖v c‖)
  have e1 : ∀ c, √|a c| ^ 2 = |a c| := fun c ↦ Real.sq_sqrt (abs_nonneg _)
  have e2 : ∀ c, (√|a c| * ‖v c‖) ^ 2 = |a c| * ‖v c‖ ^ 2 := fun c ↦ by rw [mul_pow, e1]
  simp only [e1, e2] at h2
  calc ‖∑ c ∈ s, a c • v c‖ ^ 2 ≤ (∑ c ∈ s, √|a c| * (√|a c| * ‖v c‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- The one-dimensional bumps change by at most `2 / b` in total over the corners. -/
theorem sum_abs_lineBump_add_one_sub_le {b : ℕ} (hb : 0 < b) (s : ZMod n) :
    ∑ a ∈ univ.filter (fun a : ZMod n ↦ lineCorner b a = a),
      |lineBump b a (s + 1) - lineBump b a s| ≤ 2 / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h : ∀ a, lineBump b a (s + 1) - lineBump b a s =
      (b : ℝ)⁻¹ * ((if lineCorner b (s + b • (1 : ZMod n)) = a then 1 else 0) -
        (if lineCorner b s = a then 1 else 0)) := fun a ↦ by
    have := congrFun (fwdDiff_runningAverage_self (1 : ZMod n) b
      (fun s : ZMod n ↦ if lineCorner b s = a then (1 : ℝ) else 0)) s
    simp only [fwdDiff, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hcorner : ∀ z : ZMod n, lineCorner b (lineCorner b z) = lineCorner b z :=
    fun z ↦ lineCorner_lineCorner hb z
  have hind : ∀ z : ZMod n, ∑ a ∈ univ.filter (fun a : ZMod n ↦ lineCorner b a = a),
      (if lineCorner b z = a then (1 : ℝ) else 0) = 1 := fun z ↦ by
    rw [sum_ite_eq]
    simp [hcorner z]
  calc ∑ a ∈ univ.filter (fun a : ZMod n ↦ lineCorner b a = a),
        |lineBump b a (s + 1) - lineBump b a s|
      ≤ ∑ a ∈ univ.filter (fun a : ZMod n ↦ lineCorner b a = a), (b : ℝ)⁻¹ *
          ((if lineCorner b (s + b • (1 : ZMod n)) = a then 1 else 0) +
            (if lineCorner b s = a then 1 else 0)) := by
        refine sum_le_sum fun a _ ↦ ?_
        rw [h, abs_mul, abs_inv, Nat.abs_cast]
        gcongr
        split_ifs <;> norm_num
    _ = 2 / b := by
        rw [← mul_sum, sum_add_distrib, hind, hind]
        ring

omit [DecidableEq ι] in
/-- **The bumps of the blocks change by at most `2 / b` in total over the corners.** -/
theorem sum_abs_blockBump_add_single_sub_le {L : ℕ} (hL : 0 < L) (k : ℕ) [DecidableEq ι]
    (x : ι → ZMod n) (μ : ι) :
    ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ blockCorner L k c = c),
      |blockBump L k c (x + Pi.single μ 1) - blockBump L k c x| ≤ 2 / (L ^ k : ℕ) := by
  have hb := pow_pos hL k
  have hcorners : univ.filter (fun c : ι → ZMod n ↦ blockCorner L k c = c) =
      Fintype.piFinset fun _ ↦ univ.filter fun a : ZMod n ↦ lineCorner (L ^ k) a = a := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h a ↦ congrFun h a, fun h ↦ funext h⟩
  set F : ι → ZMod n → ℝ := fun ν a ↦ if ν = μ then
    |lineBump (L ^ k) a (x μ + 1) - lineBump (L ^ k) a (x μ)| else lineBump (L ^ k) a (x ν)
  have hterm : ∀ c : ι → ZMod n, |blockBump L k c (x + Pi.single μ 1) - blockBump L k c x| =
      ∏ ν, F ν (c ν) := fun c ↦ by
    have hrest : ∀ ν ∈ univ.erase μ,
        lineBump (L ^ k) (c ν) ((x + (Pi.single μ 1 : ι → ZMod n)) ν) =
          lineBump (L ^ k) (c ν) (x ν) := fun ν hν ↦ by
      rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hν), add_zero]
    simp only [blockBump]
    rw [← mul_prod_erase univ _ (mem_univ μ), ← mul_prod_erase univ _ (mem_univ μ),
      prod_congr rfl hrest, ← sub_mul, abs_mul, Pi.add_apply, Pi.single_eq_same,
      ← mul_prod_erase univ (fun ν ↦ F ν (c ν)) (mem_univ μ)]
    congr 1
    · simp only [F, ite_eq_left rfl]
    · rw [abs_of_nonneg (prod_nonneg fun ν _ ↦ (lineBump_mem_Icc hb _ _).1)]
      refine prod_congr rfl fun ν hν ↦ ?_
      simp only [F, ite_eq_right (ne_of_mem_erase hν)]
  rw [hcorners]
  simp only [hterm]
  rw [← prod_univ_sum (fun _ : ι ↦ univ.filter fun a : ZMod n ↦ lineCorner (L ^ k) a = a) F,
    ← mul_prod_erase univ _ (mem_univ μ)]
  have hrest : ∏ ν ∈ univ.erase μ,
      ∑ a ∈ univ.filter (fun a : ZMod n ↦ lineCorner (L ^ k) a = a), F ν a = 1 :=
    prod_eq_one fun ν hν ↦ by
      simp only [F, ite_eq_right (ne_of_mem_erase hν)]
      exact sum_lineBump hb (x ν)
  rw [hrest, mul_one]
  simp only [F, ite_eq_left rfl]
  exact sum_abs_lineBump_add_one_sub_le hb (x μ)

/-- **Nearby blocks**: the corners `c₀` with `c₀ μ - c μ ∈ {-b, 0, b}` in every direction (the
`3^d` blocks of the cube around the block of `c`). -/
def IsNearBlock (L k : ℕ) (c c₀ : ι → ZMod n) : Prop :=
  ∀ μ, c₀ μ = c μ ∨ c₀ μ + ((L ^ k : ℕ) : ZMod n) = c μ ∨ c₀ μ = c μ + ((L ^ k : ℕ) : ZMod n)

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
theorem isNearBlock_comm {L k : ℕ} {c c₀ : ι → ZMod n} :
    IsNearBlock L k c c₀ ↔ IsNearBlock L k c₀ c := by
  simp only [IsNearBlock]
  refine forall_congr' fun μ ↦ ?_
  constructor
  · rintro (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h.symm)
    · exact Or.inr (Or.inl h.symm)
  · rintro (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h.symm)
    · exact Or.inr (Or.inl h.symm)

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
theorem isNearBlock_self (L k : ℕ) (c : ι → ZMod n) : IsNearBlock L k c c :=
  fun _ ↦ Or.inl rfl

instance (L k : ℕ) (c c₀ : ι → ZMod n) : Decidable (IsNearBlock L k c c₀) := by
  unfold IsNearBlock; infer_instance

omit [DecidableEq ι] in
/-- **The support of a bump is near its block**: if `χ_c(x) ≠ 0`, the blocks of `x` and of
`x + e μ` are near the block of `c`. -/
theorem isNearBlock_of_blockBump_ne_zero {L : ℕ} (hL : 0 < L) {k : ℕ} (hLn : L ^ k ∣ n)
    [DecidableEq ι] {c x : ι → ZMod n} (h : blockBump L k c x ≠ 0) (μ : ι) :
    IsNearBlock L k c (blockCorner L k x) ∧
      IsNearBlock L k c (blockCorner L k (x + Pi.single μ 1)) := by
  have hb := pow_pos hL k
  refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩
  · rcases blockBump_ne_zero hL hLn h ν with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · have hx : blockCorner L k (x + Pi.single μ 1) ν = lineCorner (L ^ k) (x ν + ((if ν = μ then
        1 else 0 : ℕ) : ZMod n)) := by
      rw [blockCorner_apply_eq_lineCorner, Pi.add_apply]
      by_cases hν : ν = μ
      · subst hν; simp
      · simp [hν]
    rcases lineCorner_add_natCast hb hLn (x ν) (t := if ν = μ then 1 else 0)
      (by split_ifs <;> omega) with h2 | h2 <;>
    rcases blockBump_ne_zero hL hLn h ν with h1 | h1 <;>
    rw [hx, h2, ← blockCorner_apply_eq_lineCorner]
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (by rw [h1]))
    · exact Or.inl (by rw [← h1])

/-- **Each block is near at most `3^d` blocks.** -/
theorem card_filter_isNearBlock_le (L k : ℕ) (c₀ : ι → ZMod n) :
    (univ.filter fun c : ι → ZMod n ↦ IsNearBlock L k c c₀).card ≤ 3 ^ Fintype.card ι := by
  set f : (ι → Fin 3) → ι → ZMod n := fun ε μ ↦
    c₀ μ + ((ε μ : ℕ) : ZMod n) * ((L ^ k : ℕ) : ZMod n) - ((L ^ k : ℕ) : ZMod n)
  have hsub : (univ.filter fun c : ι → ZMod n ↦ IsNearBlock L k c c₀) ⊆ univ.image f := by
    intro c hc
    rw [mem_filter] at hc
    rw [mem_image]
    choose ε hε using fun μ ↦ (show ∃ e : Fin 3, c μ = f (fun _ ↦ e) μ by
      rcases hc.2 μ with h | h | h
      · exact ⟨1, by simp [f, h]⟩
      · exact ⟨2, by simp [f, ← h]; ring⟩
      · exact ⟨0, by simp [f, h]⟩)
    exact ⟨ε, mem_univ _, funext fun μ ↦ (hε μ).symm⟩
  calc _ ≤ (univ.image f).card := card_le_card hsub
    _ ≤ (univ : Finset (ι → Fin 3)).card := card_image_le
    _ = 3 ^ Fintype.card ι := by simp

/-- **Sums of a function of the block corner**: `∑_x F (c(x)) = b^d ∑_{corners} F`. -/
theorem sum_blockCorner_eq_mul_sum_corners {L k : ℕ} (hL : 0 < L) (hLn : L ^ k ∣ n)
    (F : (ι → ZMod n) → ℝ) :
    ∑ x, F (blockCorner L k x) = ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι *
      ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ blockCorner L k c = c), F c := by
  rw [← sum_fiberwise_of_maps_to (s := univ)
    (t := univ.filter fun c : ι → ZMod n ↦ blockCorner L k c = c) (g := blockCorner L k)
    (fun x _ ↦ by rw [mem_filter]; exact ⟨mem_univ _, blockCorner_blockCorner hL k x⟩), mul_sum]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [mem_filter] at hc
  have hcard := card_filter_blockCorner_eq (ι := ι) hL hLn c
  rw [hc.2] at hcard
  rw [sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  rw [show (univ.filter fun x ↦ blockCorner L k x = c) = (univ.filter fun x ↦ blockCorner L k x =
    c) from rfl, hcard]
  push_cast
  ring

end GlueAux

/-! ### The gluing of local potentials -/

section Glue

omit [InnerProductSpace ℝ E] in
/-- **The error of a field on the bonds inside the block of `c₀`**:
`∑_{μ, x, x + e μ ∈ B(c₀)} ‖A μ x - (f (x + e μ) - f x)‖²`. -/
noncomputable def blockError (L k : ℕ) (A : ι → (ι → ZMod n) → E) (c₀ : ι → ZMod n)
    (f : (ι → ZMod n) → E) : ℝ :=
  ∑ μ, ∑ x, if blockCorner L k x = c₀ ∧ blockCorner L k (x + Pi.single μ 1) = c₀ then
    ‖A μ x - (f (x + Pi.single μ 1) - f x)‖ ^ 2 else 0

omit [InnerProductSpace ℝ E] in
/-- **The error of a field on the bonds between the blocks near `c`**. -/
noncomputable def nearError (L k : ℕ) (A : ι → (ι → ZMod n) → E) (c : ι → ZMod n)
    (f : (ι → ZMod n) → E) : ℝ :=
  ∑ μ, ∑ x, if IsNearBlock L k c (blockCorner L k x) ∧
      IsNearBlock L k c (blockCorner L k (x + Pi.single μ 1)) then
    ‖A μ x - (f (x + Pi.single μ 1) - f x)‖ ^ 2 else 0

omit [InnerProductSpace ℝ E] in
theorem blockError_nonneg (L k : ℕ) (A : ι → (ι → ZMod n) → E) (c₀ : ι → ZMod n)
    (f : (ι → ZMod n) → E) : 0 ≤ blockError L k A c₀ f :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

omit [InnerProductSpace ℝ E] in
theorem nearError_nonneg (L k : ℕ) (A : ι → (ι → ZMod n) → E) (c : ι → ZMod n)
    (f : (ι → ZMod n) → E) : 0 ≤ nearError L k A c f :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

omit [InnerProductSpace ℝ E] in
/-- The bonds inside a near block are near bonds. -/
theorem blockError_le_nearError {L k : ℕ} (A : ι → (ι → ZMod n) → E) {c c₀ : ι → ZMod n}
    (h : IsNearBlock L k c c₀) (f : (ι → ZMod n) → E) :
    blockError L k A c₀ f ≤ nearError L k A c f := by
  refine sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1 ▸ h, h1.2 ▸ h⟩ h2
  · positivity
  · exact le_rfl

omit [InnerProductSpace ℝ E] in
/-- **The near blocks of `c` carry disjoint bond sets**: `∑_{c₀ near c} blockError c₀ ≤
nearError c`. -/
theorem sum_blockError_le_nearError {L k : ℕ} (A : ι → (ι → ZMod n) → E) (c : ι → ZMod n)
    (f : (ι → ZMod n) → E) :
    ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ IsNearBlock L k c c₀), blockError L k A c₀ f ≤
      nearError L k A c f := by
  simp only [blockError, nearError]
  rw [sum_comm]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [sum_comm]
  refine sum_le_sum fun x _ ↦ ?_
  rw [sum_filter]
  by_cases hx : IsNearBlock L k c (blockCorner L k x) ∧
      IsNearBlock L k c (blockCorner L k (x + Pi.single μ 1))
  · rw [ite_eq_left hx, Finset.sum_eq_single (blockCorner L k x)]
    · by_cases hb : blockCorner L k (x + Pi.single μ 1) = blockCorner L k x
      · simp [hx.1, hb]
      · simp [hb]
    · intro c₀ _ hc₀
      split_ifs with h1 h2 <;> try rfl
      exact absurd h2.1.symm hc₀
    · simp
  · rw [ite_eq_right hx]
    refine le_of_eq (sum_eq_zero fun c₀ _ ↦ ?_)
    split_ifs with h1 h2 <;> try rfl
    exact absurd ⟨h2.1 ▸ h1, h2.2 ▸ h1⟩ hx

/-- **The cell Poincaré inequality for two local fields**: if `λ` and `λ'` both have vanishing
sum on the block of `c₀`, then
`∑_{B(c₀)} ‖λ - λ'‖² ≤ d b² (blockError c₀ λ + blockError c₀ λ')`. -/
theorem sum_norm_sub_sq_le_blockError {L k : ℕ} (hL : 0 < L) (hLn : L ^ k ∣ n)
    (A : ι → (ι → ZMod n) → E) {c₀ : ι → ZMod n} (hc₀ : blockCorner L k c₀ = c₀)
    {f f' : (ι → ZMod n) → E}
    (hf : ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀), f x = 0)
    (hf' : ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀), f' x = 0) :
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀), ‖f x - f' x‖ ^ 2 ≤
      Fintype.card ι * ((L ^ k : ℕ) : ℝ) ^ 2 *
        (blockError L k A c₀ f + blockError L k A c₀ f') := by
  have h0 : ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀), (f - f') x = 0 := by
    simp only [Pi.sub_apply, sum_sub_distrib, hf, hf', sub_zero]
  have hP := sum_norm_sq_le_of_sum_block_eq_zero hL hLn hc₀ h0
  simp only [Pi.sub_apply] at hP
  refine hP.trans ?_
  have hpt : ∀ μ x, (if blockCorner L k x = c₀ ∧ blockCorner L k (x + Pi.single μ 1) = c₀ then
      ‖f (x + Pi.single μ 1) - f' (x + Pi.single μ 1) - (f x - f' x)‖ ^ 2 else 0) ≤
      2 * ((if blockCorner L k x = c₀ ∧ blockCorner L k (x + Pi.single μ 1) = c₀ then
        ‖A μ x - (f (x + Pi.single μ 1) - f x)‖ ^ 2 else 0) +
      (if blockCorner L k x = c₀ ∧ blockCorner L k (x + Pi.single μ 1) = c₀ then
        ‖A μ x - (f' (x + Pi.single μ 1) - f' x)‖ ^ 2 else 0)) := fun μ x ↦ by
    split_ifs
    · have e : f (x + Pi.single μ 1) - f' (x + Pi.single μ 1) - (f x - f' x) =
          (A μ x - (f' (x + Pi.single μ 1) - f' x)) - (A μ x - (f (x + Pi.single μ 1) - f x)) := by
        abel
      rw [e]
      have := norm_sub_le (A μ x - (f' (x + Pi.single μ 1) - f' x))
        (A μ x - (f (x + Pi.single μ 1) - f x))
      nlinarith [norm_nonneg (A μ x - (f' (x + Pi.single μ 1) - f' x)),
        norm_nonneg (A μ x - (f (x + Pi.single μ 1) - f x)),
        norm_nonneg ((A μ x - (f' (x + Pi.single μ 1) - f' x)) -
          (A μ x - (f (x + Pi.single μ 1) - f x))),
        sq_nonneg (‖A μ x - (f' (x + Pi.single μ 1) - f' x)‖ -
          ‖A μ x - (f (x + Pi.single μ 1) - f x)‖)]
    · norm_num
  have hsum : ∑ μ, ∑ x, (if blockCorner L k x = c₀ ∧ blockCorner L k (x + Pi.single μ 1) = c₀
      then ‖f (x + Pi.single μ 1) - f' (x + Pi.single μ 1) - (f x - f' x)‖ ^ 2 else 0) ≤
      2 * (blockError L k A c₀ f + blockError L k A c₀ f') := by
    simp only [blockError, ← sum_add_distrib, mul_sum]
    exact sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ hpt μ x
  calc Fintype.card ι / 2 * ((L ^ k : ℕ) : ℝ) ^ 2 * ∑ μ, ∑ x,
        (if blockCorner L k x = c₀ ∧ blockCorner L k (x + Pi.single μ 1) = c₀ then
          ‖f (x + Pi.single μ 1) - f' (x + Pi.single μ 1) - (f x - f' x)‖ ^ 2 else 0)
      ≤ Fintype.card ι / 2 * ((L ^ k : ℕ) : ℝ) ^ 2 *
          (2 * (blockError L k A c₀ f + blockError L k A c₀ f')) := by
        gcongr
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] [NeZero n] [InnerProductSpace ℝ E] in
theorem norm_add_sq_le_two_mul (a c : E) : ‖a + c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have := norm_add_le a c
  nlinarith [norm_nonneg a, norm_nonneg c, norm_nonneg (a + c), sq_nonneg (‖a‖ - ‖c‖)]

/-- The constant of the gluing: `4 + 8 d² (1 + 3^d) (1 + d (2 + 36^d 2^{d+4}))`. -/
noncomputable def glueConst (d : ℕ) : ℝ :=
  4 + 8 * d ^ 2 * (1 + 3 ^ d) * (1 + d * (2 + 36 ^ d * 2 ^ (d + 4)))

/-- **The gluing of local potentials** (flat, one level): if for every corner `c` the field `λ_c`
has vanishing sum on each block near `c`, then there is a field `Λ` with vanishing sums on every
block and `∑_{μ, x} ‖A μ x - (Λ (x + e μ) - Λ x)‖² ≤ K_d ∑_c nearError c λ_c`,
`K_d = glueConst d`: `Λ = ∑_c χ_c λ_c - H g`, `χ_c` the bumps of the blocks and `H g` the
interpolation of the block sums `g` of `∑_c χ_c λ_c`. -/
theorem exists_sum_block_eq_zero_and_sum_norm_sub_grad_sq_le {L k : ℕ} (hL : 0 < L)
    (hLn : L ^ k ∣ n) (A : ι → (ι → ZMod n) → E) (lam : (ι → ZMod n) → (ι → ZMod n) → E)
    (hlam : ∀ c c₀, blockCorner L k c = c → blockCorner L k c₀ = c₀ → IsNearBlock L k c c₀ →
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀), lam c x = 0) :
    ∃ Λ : (ι → ZMod n) → E,
      (∀ c, blockCorner L k c = c →
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c), Λ x = 0) ∧
      ∑ μ, ∑ x, ‖A μ x - (Λ (x + Pi.single μ 1) - Λ x)‖ ^ 2 ≤
        glueConst (Fintype.card ι) * ∑ c ∈ univ.filter
          (fun c : ι → ZMod n ↦ blockCorner L k c = c), nearError L k A c (lam c) := by
  set C := univ.filter (fun c : ι → ZMod n ↦ blockCorner L k c = c) with hC
  set b : ℝ := ((L ^ k : ℕ) : ℝ) with hbdef
  set d := Fintype.card ι with hd
  have hb0 : 0 < L ^ k := pow_pos hL k
  have hb : (0 : ℝ) < b := by rw [hbdef]; exact_mod_cast hb0
  have hmemC' : ∀ c, c ∈ C ↔ blockCorner L k c = c := fun c ↦ by
    rw [hC, mem_filter]; simp
  have hmemC : ∀ x, blockCorner L k x ∈ C := fun x ↦
    (hmemC' _).2 (blockCorner_blockCorner hL k x)
  set Λt : (ι → ZMod n) → E := fun x ↦ ∑ c ∈ C, blockBump L k c x • lam c x with hΛt
  set g : (ι → ZMod n) → E := fun c₀ ↦
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀), Λt x with hg
  obtain ⟨ψ, hψsum, hψgrad⟩ := exists_sum_blockCorner_eq_and_sum_norm_add_single_sub_sq_le hL hLn g
  set P : (ι → ZMod n) → (ι → ZMod n) → ℝ := fun c c₀ ↦ blockError L k A c₀ (lam c) with hP
  set S := ∑ c ∈ C, nearError L k A c (lam c) with hS
  set Z := ∑ c₀ ∈ C, ∑ c ∈ C.filter (fun c ↦ IsNearBlock L k c c₀), (P c c₀ + P c₀ c₀) with hZ
  have hS0 : 0 ≤ S := sum_nonneg fun c _ ↦ nearError_nonneg _ _ _ _ _
  -- `Z ≤ (1 + 3^d) S`
  have hZS : Z ≤ (1 + 3 ^ d) * S := by
    have h1 : ∑ c₀ ∈ C, ∑ c ∈ C.filter (fun c ↦ IsNearBlock L k c c₀), P c c₀ ≤ S := by
      have e : ∑ c₀ ∈ C, ∑ c ∈ C.filter (fun c ↦ IsNearBlock L k c c₀), P c c₀ =
          ∑ c ∈ C, ∑ c₀ ∈ C.filter (fun c₀ ↦ IsNearBlock L k c c₀), P c c₀ := by
        simp only [sum_filter]
        rw [sum_comm]
      rw [e]
      refine sum_le_sum fun c _ ↦ ?_
      refine le_trans ?_ (sum_blockError_le_nearError A c (lam c))
      refine sum_le_sum_of_subset_of_nonneg (fun c₀ hc₀ ↦ ?_) fun _ _ _ ↦ blockError_nonneg ..
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc₀).2⟩
    have h2 : ∑ c₀ ∈ C, ∑ c ∈ C.filter (fun c ↦ IsNearBlock L k c c₀), P c₀ c₀ ≤ 3 ^ d * S := by
      rw [hS, mul_sum]
      refine sum_le_sum fun c₀ hc₀ ↦ ?_
      rw [sum_const, nsmul_eq_mul]
      have hcard : ((C.filter fun c ↦ IsNearBlock L k c c₀).card : ℝ) ≤ 3 ^ d := by
        have := card_filter_isNearBlock_le (ι := ι) L k c₀
        have h' : (C.filter fun c ↦ IsNearBlock L k c c₀).card ≤
            (univ.filter fun c : ι → ZMod n ↦ IsNearBlock L k c c₀).card :=
          card_le_card fun c hc ↦ by
            rw [mem_filter] at hc ⊢; exact ⟨mem_univ _, hc.2⟩
        exact_mod_cast h'.trans this
      exact mul_le_mul hcard (blockError_le_nearError A (isNearBlock_self L k c₀) _)
        (blockError_nonneg ..) (by positivity)
    rw [hZ]
    simp only [sum_add_distrib]
    linarith
  -- the local cell estimate
  have hcell : ∀ c₀ ∈ C, ∀ c ∈ C.filter (fun c ↦ IsNearBlock L k c c₀),
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀), ‖lam c x - lam c₀ x‖ ^ 2 ≤
        d * b ^ 2 * (P c c₀ + P c₀ c₀) := by
    intro c₀ hc₀ c hc
    have hc₀' : blockCorner L k c₀ = c₀ := (hmemC' c₀).1 hc₀
    have hc' : blockCorner L k c = c := (hmemC' c).1 (mem_filter.1 hc).1
    exact sum_norm_sub_sq_le_blockError hL hLn A hc₀' (hlam c c₀ hc' hc₀' (mem_filter.1 hc).2)
      (hlam c₀ c₀ hc₀' hc₀' (isNearBlock_self L k c₀))
  -- weights of the bumps
  have hχ : ∀ c x : ι → ZMod n, blockBump L k c x ∈ Set.Icc (0 : ℝ) 1 := fun c x ↦
    blockBump_mem_Icc hL k c x
  have hχsum : ∀ x, ∑ c ∈ C, blockBump L k c x = 1 := fun x ↦ sum_blockBump hL k x
  -- a convex combination of vectors
  have hconv : ∀ (x : ι → ZMod n) (v : (ι → ZMod n) → E) (q : (ι → ZMod n) → Prop)
      [DecidablePred q], (∀ c ∈ C, blockBump L k c x ≠ 0 → q c) →
      ‖∑ c ∈ C, blockBump L k c x • v c‖ ^ 2 ≤ ∑ c ∈ C, if q c then ‖v c‖ ^ 2 else 0 := by
    intro x v q _ hq
    refine (norm_sum_smul_sq_le C _ v).trans ?_
    have e : ∑ c ∈ C, |blockBump L k c x| = 1 := by
      rw [← hχsum x]; exact sum_congr rfl fun c _ ↦ abs_of_nonneg (hχ c x).1
    rw [e, one_mul]
    refine sum_le_sum fun c hc ↦ ?_
    rw [abs_of_nonneg (hχ c x).1]
    by_cases h0 : blockBump L k c x = 0
    · rw [h0, zero_mul]; split_ifs <;> positivity
    · rw [ite_eq_left (hq c hc h0)]
      exact mul_le_of_le_one_left (by positivity) (hχ c x).2
  -- the block sums of `Λt`
  have hg_eq : ∀ c₀ ∈ C, g c₀ = ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀),
      ∑ c ∈ C, blockBump L k c x • (lam c x - lam c₀ x) := by
    intro c₀ hc₀
    have hz := hlam c₀ c₀ ((hmemC' c₀).1 hc₀) ((hmemC' c₀).1 hc₀) (isNearBlock_self L k c₀)
    have h1 : ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀),
        ∑ c ∈ C, blockBump L k c x • lam c₀ x = 0 := by
      rw [← hz]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_smul, hχsum x, one_smul]
    simp only [smul_sub, sum_sub_distrib, h1, sub_zero, hg, hΛt]
  have hg_bd : ∀ c₀ ∈ C, ‖g c₀‖ ^ 2 ≤
      b ^ d * (d * b ^ 2 * ∑ c ∈ C.filter (fun c ↦ IsNearBlock L k c c₀), (P c c₀ + P c₀ c₀)) := by
    intro c₀ hc₀
    have hc₀' : blockCorner L k c₀ = c₀ := (hmemC' c₀).1 hc₀
    have hcard : ((univ.filter fun x ↦ blockCorner L k x = c₀).card : ℝ) = b ^ d := by
      have h := card_filter_blockCorner_eq (ι := ι) hL hLn c₀
      rw [hc₀'] at h
      rw [h, hbdef]; push_cast; rfl
    rw [hg_eq c₀ hc₀]
    calc ‖∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀),
          ∑ c ∈ C, blockBump L k c x • (lam c x - lam c₀ x)‖ ^ 2
        ≤ (∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀),
            ‖∑ c ∈ C, blockBump L k c x • (lam c x - lam c₀ x)‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ b ^ d * ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀),
            ‖∑ c ∈ C, blockBump L k c x • (lam c x - lam c₀ x)‖ ^ 2 := by
          rw [← hcard]; exact sq_sum_le_card_mul_sum_sq
      _ ≤ b ^ d * ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀),
            ∑ c ∈ C, (if IsNearBlock L k c c₀ then ‖lam c x - lam c₀ x‖ ^ 2 else 0) := by
          gcongr with x hx
          refine hconv x (fun c ↦ lam c x - lam c₀ x) (fun c ↦ IsNearBlock L k c c₀)
            fun c _ h0 ν ↦ ?_
          rw [← (mem_filter.1 hx).2]
          exact (blockBump_ne_zero hL hLn h0 ν).elim Or.inl fun h ↦ Or.inr (Or.inl h)
      _ = b ^ d * ∑ c ∈ C.filter (fun c ↦ IsNearBlock L k c c₀),
            ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀), ‖lam c x - lam c₀ x‖ ^ 2 := by
          rw [sum_comm, sum_filter (s := C) (p := fun c ↦ IsNearBlock L k c c₀)]
          refine congrArg _ (sum_congr rfl fun c _ ↦ ?_)
          split_ifs with h
          · rfl
          · simp
      _ ≤ b ^ d * ∑ c ∈ C.filter (fun c ↦ IsNearBlock L k c c₀),
            d * b ^ 2 * (P c c₀ + P c₀ c₀) := by
          gcongr with c hc
          exact hcell c₀ hc₀ c hc
      _ = _ := by simp only [mul_sum]
  have hZ0 : 0 ≤ Z := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    add_nonneg (blockError_nonneg ..) (blockError_nonneg ..)
  set K : ℝ := 2 + 36 ^ d * 2 ^ (d + 4) with hK
  have hK0 : 0 ≤ K := by positivity
  -- (T3) the interpolation of the block sums
  have hgsum : ∑ c₀ ∈ C, ‖g c₀‖ ^ 2 ≤ b ^ d * (d * b ^ 2 * Z) := by
    calc _ ≤ ∑ c₀ ∈ C, b ^ d * (d * b ^ 2 *
          ∑ c ∈ C.filter (fun c ↦ IsNearBlock L k c c₀), (P c c₀ + P c₀ c₀)) := sum_le_sum hg_bd
      _ = _ := by rw [hZ, mul_sum, mul_sum]
  have hD : ∑ ν, ∑ x, ‖g (blockCorner L k (x + (L ^ k) • (Pi.single ν 1 : ι → ZMod n))) -
      g (blockCorner L k x)‖ ^ 2 ≤ 4 * d * (b ^ d * ∑ c₀ ∈ C, ‖g c₀‖ ^ 2) := by
    have htrans : ∀ ν, ∑ x, ‖g (blockCorner L k (x + (L ^ k) •
        (Pi.single ν 1 : ι → ZMod n)))‖ ^ 2 = ∑ x, ‖g (blockCorner L k x)‖ ^ 2 := fun ν ↦
      Fintype.sum_equiv (Equiv.addRight _) _ _ fun x ↦ rfl
    have hfib : ∑ x, ‖g (blockCorner L k x)‖ ^ 2 = b ^ d * ∑ c₀ ∈ C, ‖g c₀‖ ^ 2 :=
      sum_blockCorner_eq_mul_sum_corners hL hLn (fun c ↦ ‖g c‖ ^ 2)
    calc _ ≤ ∑ ν : ι, ∑ x, (2 * ‖g (blockCorner L k (x + (L ^ k) •
            (Pi.single ν 1 : ι → ZMod n)))‖ ^ 2 + 2 * ‖g (blockCorner L k x)‖ ^ 2) := by
          refine sum_le_sum fun ν _ ↦ sum_le_sum fun x _ ↦ ?_
          have h := norm_add_sq_le_two_mul (g (blockCorner L k (x + (L ^ k) •
            (Pi.single ν 1 : ι → ZMod n)))) (-g (blockCorner L k x))
          rwa [← sub_eq_add_neg, norm_neg] at h
      _ = ∑ _ν : ι, 4 * ∑ x, ‖g (blockCorner L k x)‖ ^ 2 := by
          refine sum_congr rfl fun ν _ ↦ ?_
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, htrans]
          ring
      _ = 4 * d * (b ^ d * ∑ c₀ ∈ C, ‖g c₀‖ ^ 2) := by
          rw [sum_const, card_univ, nsmul_eq_mul, hfib, hd]
          ring
  have hT3 : ∑ μ, ∑ x, ‖ψ (x + Pi.single μ 1) - ψ x‖ ^ 2 ≤ 4 * d ^ 3 * K * Z := by
    calc _ ≤ ∑ _μ : ι, K / b ^ (2 * d + 2) * ∑ ν, ∑ x, ‖g (blockCorner L k (x + (L ^ k) •
          (Pi.single ν 1 : ι → ZMod n))) - g (blockCorner L k x)‖ ^ 2 :=
          sum_le_sum fun μ _ ↦ hψgrad μ
      _ = d * (K / b ^ (2 * d + 2) * ∑ ν, ∑ x, ‖g (blockCorner L k (x + (L ^ k) •
          (Pi.single ν 1 : ι → ZMod n))) - g (blockCorner L k x)‖ ^ 2) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ d * (K / b ^ (2 * d + 2) * (4 * d * (b ^ d * (b ^ d * (d * b ^ 2 * Z))))) := by
          gcongr
          exact hD.trans (by gcongr)
      _ = 4 * d ^ 3 * K * Z := by
          field_simp
          ring
  -- the local cell sums near a block
  have hB : ∀ c₀ ∈ C, ∑ y ∈ univ.filter (fun y ↦ blockCorner L k y = c₀),
      ∑ c ∈ C, (if IsNearBlock L k c c₀ then ‖lam c y - lam c₀ y‖ ^ 2 else 0) ≤
        d * b ^ 2 * ∑ c ∈ C.filter (fun c ↦ IsNearBlock L k c c₀), (P c c₀ + P c₀ c₀) := by
    intro c₀ hc₀
    rw [sum_comm, sum_filter (s := C) (p := fun c ↦ IsNearBlock L k c c₀), mul_sum]
    refine sum_le_sum fun c hc ↦ ?_
    split_ifs with h
    · exact hcell c₀ hc₀ c (mem_filter.2 ⟨hc, h⟩)
    · simp
  -- the pointwise decomposition
  have hident : ∀ μ x, A μ x - (Λt (x + Pi.single μ 1) - Λt x) =
      ∑ c ∈ C, blockBump L k c x • (A μ x - (lam c (x + Pi.single μ 1) - lam c x)) -
      ∑ c ∈ C, (blockBump L k c (x + Pi.single μ 1) - blockBump L k c x) •
        (lam c (x + Pi.single μ 1) -
          lam (blockCorner L k (x + Pi.single μ 1)) (x + Pi.single μ 1)) := by
    intro μ x
    have e1 : ∑ c ∈ C, blockBump L k c x • A μ x = A μ x := by
      rw [← sum_smul, hχsum, one_smul]
    have e2 : ∑ c ∈ C, blockBump L k c (x + Pi.single μ 1) •
        lam (blockCorner L k (x + Pi.single μ 1)) (x + Pi.single μ 1) -
        ∑ c ∈ C, blockBump L k c x •
          lam (blockCorner L k (x + Pi.single μ 1)) (x + Pi.single μ 1) = 0 := by
      rw [← sum_smul, ← sum_smul, hχsum, hχsum, sub_self]
    simp only [hΛt, smul_sub, sub_smul, sum_sub_distrib]
    rw [e1, e2]
    abel
  -- (T1)
  have hT1 : ∀ μ x, ‖∑ c ∈ C, blockBump L k c x •
      (A μ x - (lam c (x + Pi.single μ 1) - lam c x))‖ ^ 2 ≤
      ∑ c ∈ C, (if IsNearBlock L k c (blockCorner L k x) ∧
        IsNearBlock L k c (blockCorner L k (x + Pi.single μ 1)) then
          ‖A μ x - (lam c (x + Pi.single μ 1) - lam c x)‖ ^ 2 else 0) := fun μ x ↦
    hconv x _ _ fun c _ h0 ↦ isNearBlock_of_blockBump_ne_zero hL hLn h0 μ
  have hT1sum : ∑ μ, ∑ x, ∑ c ∈ C, (if IsNearBlock L k c (blockCorner L k x) ∧
      IsNearBlock L k c (blockCorner L k (x + Pi.single μ 1)) then
        ‖A μ x - (lam c (x + Pi.single μ 1) - lam c x)‖ ^ 2 else 0) = S := by
    rw [hS]
    simp only [nearError]
    rw [sum_congr rfl fun μ _ ↦ sum_comm, sum_comm]
  -- (T2)
  set N2 : (ι → ZMod n) → ℝ := fun y ↦ ∑ c ∈ C, (if IsNearBlock L k c (blockCorner L k y) then
    ‖lam c y - lam (blockCorner L k y) y‖ ^ 2 else 0) with hN2
  have hT2 : ∀ μ x, ‖∑ c ∈ C, (blockBump L k c (x + Pi.single μ 1) - blockBump L k c x) •
      (lam c (x + Pi.single μ 1) -
        lam (blockCorner L k (x + Pi.single μ 1)) (x + Pi.single μ 1))‖ ^ 2 ≤
      2 / b ^ 2 * N2 (x + Pi.single μ 1) := by
    intro μ x
    refine (norm_sum_smul_sq_le C _ _).trans ?_
    have h1 := sum_abs_blockBump_add_single_sub_le hL k x μ
    have h2 : ∑ c ∈ C, |blockBump L k c (x + Pi.single μ 1) - blockBump L k c x| *
        ‖lam c (x + Pi.single μ 1) -
          lam (blockCorner L k (x + Pi.single μ 1)) (x + Pi.single μ 1)‖ ^ 2 ≤
        1 / b * N2 (x + Pi.single μ 1) := by
      rw [hN2, mul_sum]
      refine sum_le_sum fun c _ ↦ ?_
      have ha := abs_blockBump_add_single_sub_le hL k c x μ
      by_cases h0 : blockBump L k c (x + Pi.single μ 1) - blockBump L k c x = 0
      · rw [h0, abs_zero, zero_mul]; split_ifs <;> positivity
      · have hnear : IsNearBlock L k c (blockCorner L k (x + Pi.single μ 1)) := by
          by_cases hx : blockBump L k c x = 0
          · have hy : blockBump L k c (x + Pi.single μ 1) ≠ 0 := by
              intro hy; exact h0 (by rw [hx, hy, sub_zero])
            exact fun ν ↦ (blockBump_ne_zero hL hLn hy ν).elim Or.inl fun h ↦ Or.inr (Or.inl h)
          · exact (isNearBlock_of_blockBump_ne_zero hL hLn hx μ).2
        rw [ite_eq_left hnear]
        exact mul_le_mul_of_nonneg_right ha (by positivity)
    calc (∑ c ∈ C, |blockBump L k c (x + Pi.single μ 1) - blockBump L k c x|) *
          ∑ c ∈ C, |blockBump L k c (x + Pi.single μ 1) - blockBump L k c x| *
            ‖lam c (x + Pi.single μ 1) -
              lam (blockCorner L k (x + Pi.single μ 1)) (x + Pi.single μ 1)‖ ^ 2
        ≤ 2 / b * (1 / b * N2 (x + Pi.single μ 1)) :=
          mul_le_mul h1 h2 (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 2 / b ^ 2 * N2 (x + Pi.single μ 1) := by ring
  have hN2sum : ∑ y, N2 y ≤ d * b ^ 2 * Z := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := C) (g := blockCorner L k)
      (fun y _ ↦ hmemC y), hZ, mul_sum]
    refine sum_le_sum fun c₀ hc₀ ↦ ?_
    refine le_trans (le_of_eq (sum_congr rfl fun y hy ↦ ?_)) (hB c₀ hc₀)
    simp only [hN2]
    rw [(mem_filter.1 hy).2]
  have hT2sum : ∑ μ : ι, ∑ x : ι → ZMod n, 2 / b ^ 2 * N2 (x + Pi.single μ 1) ≤
      2 * d ^ 2 * Z := by
    have htr : ∀ μ : ι, ∑ x : ι → ZMod n, N2 (x + Pi.single μ 1) = ∑ y, N2 y := fun μ ↦
      Fintype.sum_equiv (Equiv.addRight _) _ _ fun x ↦ rfl
    simp only [← mul_sum, htr]
    rw [sum_const, card_univ, nsmul_eq_mul]
    calc 2 / b ^ 2 * ((Fintype.card ι : ℝ) * ∑ y, N2 y) ≤
          2 / b ^ 2 * (d * (d * b ^ 2 * Z)) := by
          gcongr
      _ = 2 * d ^ 2 * Z := by field_simp
  -- assembly
  have hpt : ∀ μ x, ‖A μ x - ((Λt - ψ) (x + Pi.single μ 1) - (Λt - ψ) x)‖ ^ 2 ≤
      4 * ∑ c ∈ C, (if IsNearBlock L k c (blockCorner L k x) ∧
        IsNearBlock L k c (blockCorner L k (x + Pi.single μ 1)) then
          ‖A μ x - (lam c (x + Pi.single μ 1) - lam c x)‖ ^ 2 else 0) +
      4 * (2 / b ^ 2 * N2 (x + Pi.single μ 1)) +
      2 * ‖ψ (x + Pi.single μ 1) - ψ x‖ ^ 2 := by
    intro μ x
    have e : A μ x - ((Λt - ψ) (x + Pi.single μ 1) - (Λt - ψ) x) =
        (A μ x - (Λt (x + Pi.single μ 1) - Λt x)) + (ψ (x + Pi.single μ 1) - ψ x) := by
      simp only [Pi.sub_apply]; abel
    rw [e]
    refine (norm_add_sq_le_two_mul _ _).trans ?_
    rw [hident μ x, sub_eq_add_neg]
    have h := norm_add_sq_le_two_mul (∑ c ∈ C, blockBump L k c x •
      (A μ x - (lam c (x + Pi.single μ 1) - lam c x)))
      (-∑ c ∈ C, (blockBump L k c (x + Pi.single μ 1) - blockBump L k c x) •
        (lam c (x + Pi.single μ 1) -
          lam (blockCorner L k (x + Pi.single μ 1)) (x + Pi.single μ 1)))
    rw [norm_neg] at h
    have := hT1 μ x
    have := hT2 μ x
    nlinarith
  refine ⟨Λt - ψ, fun c hc ↦ ?_, ?_⟩
  · simp only [Pi.sub_apply]
    rw [sum_sub_distrib, hψsum c hc, sub_eq_zero]
  calc ∑ μ, ∑ x, ‖A μ x - ((Λt - ψ) (x + Pi.single μ 1) - (Λt - ψ) x)‖ ^ 2
      ≤ ∑ μ, ∑ x, (4 * ∑ c ∈ C, (if IsNearBlock L k c (blockCorner L k x) ∧
          IsNearBlock L k c (blockCorner L k (x + Pi.single μ 1)) then
            ‖A μ x - (lam c (x + Pi.single μ 1) - lam c x)‖ ^ 2 else 0) +
          4 * (2 / b ^ 2 * N2 (x + Pi.single μ 1)) +
          2 * ‖ψ (x + Pi.single μ 1) - ψ x‖ ^ 2) :=
        sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ hpt μ x
    _ = 4 * (∑ μ, ∑ x, ∑ c ∈ C, (if IsNearBlock L k c (blockCorner L k x) ∧
          IsNearBlock L k c (blockCorner L k (x + Pi.single μ 1)) then
            ‖A μ x - (lam c (x + Pi.single μ 1) - lam c x)‖ ^ 2 else 0)) +
        4 * (∑ μ, ∑ x, 2 / b ^ 2 * N2 (x + Pi.single μ 1)) +
        2 * (∑ μ, ∑ x, ‖ψ (x + Pi.single μ 1) - ψ x‖ ^ 2) := by
        simp only [sum_add_distrib, mul_sum]
        rfl
    _ ≤ 4 * S + 4 * (2 * d ^ 2 * Z) + 2 * (4 * d ^ 3 * K * Z) := by
        rw [hT1sum]
        gcongr
    _ ≤ glueConst d * S := by
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        have hc : 0 ≤ 8 * (d : ℝ) ^ 2 * (1 + d * K) := by positivity
        have := mul_le_mul_of_nonneg_left hZS hc
        simp only [glueConst, ← hK]
        nlinarith

end Glue

end LatticeGauge.Multiscale
