/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.OneFormSliceLocal
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurl
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincareOneForm

/-!
# The flat slice of `1`-forms on the torus (one level)

On the torus `(ℤ/n)^ι` with the blocks of side `b = L ^ k`, `b ∣ n`, `3 b < n`, every `1`-form
`A` is, up to the gradient of a field `Λ` with vanishing block sums (a gauge direction of `N(Q')`
of T. Bałaban, CMP 99 (1985), 389, (3.21) at `U = 1`, one level), controlled by its curl and its
block line sums (`exists_sum_block_eq_zero_and_sum_norm_sub_grad_sq_le_curl`):

  `∑_{μ, x} ‖A μ x - ∇_μ Λ x‖² ≤ K_d (b² ∑_{μ, ν, x} ‖curl A‖² + b^{-d-2} ∑_{μ, c₀} ‖Q A‖²)`,

`Q A (c₀, μ) = blockLineSum A μ c₀` the line sums of CMP 99 (3.15)–(3.16) before normalisation,
`K_d = flatSliceConst d` depending on the dimension only (uniform in `n`, `L`, `k`). This is the
**slice** `hP` of `Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect` for the flat one-level
`1`-form coercivity. The proof glues (`exists_sum_block_eq_zero_and_sum_norm_sub_grad_sq_le`) the
local slices on the cubes of the near blocks (`exists_sum_block_eq_zero_and_nearError_le`); each
plaquette and each block line sum is counted by at most `3^d` cubes
(`sum_nearCurl_le`, `sum_nearLine_le`).

**The colour form** (`exists_sum_euclideanField_eq_zero_and_sum_norm_sub_torusDiffMatrix_sq_le`):
for `1`-forms `v` on the links and colours, `A μ x = v(x, μ) ∈ ℂ^κ`, the flat covariant difference
`D = torusDiffMatrix 1`, the flat curl `C = covariantCurlMatrix e 1` (`(C v)(x, (μ, ν)) =
curl A`, `euclideanField_covariantCurlMatrix_one_mulVec`) and the line sums of the blocks
`Q_k = levelLineSum o L k 1` (`= blockLineSum`, `levelLineSum_one_eq_blockLineSum`). Gradients
have no curl and, with vanishing block sums, no line sums. With the averaging energy of CMP 99
(3.16) on the uniform geometry (`lineAverageEnergy_univ_const_univ`, the bonds of level `k`) this
is the hypothesis `hP` of `Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect` at the flat field, in the
weighted norm `ℓ^{-2} ‖·‖²`, `ℓ = L ^ k`
(`exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le`):

  `∑ ℓ^{-2} ‖v - D w‖² ≤ K_d max(1, a⁻¹) (‖C (v - D w)‖² + lineAverageEnergy (v - D w))`.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Counting the near cubes -/

section Count

omit [DecidableEq ι] in
/-- **A block is near at most `3^d` corners**: `∑_{c ∈ s} [c near c₀] a ≤ 3^d a` for `a ≥ 0`. -/
theorem sum_ite_isNearBlock_le (L k : ℕ) (s : Finset (ι → ZMod n)) (c₀ : ι → ZMod n) {a : ℝ}
    (ha : 0 ≤ a) :
    ∑ c ∈ s, (if IsNearBlock L k c c₀ then a else 0) ≤ 3 ^ Fintype.card ι * a := by
  classical
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ ha
  have h1 : (s.filter fun c ↦ IsNearBlock L k c c₀).card ≤
      (univ.filter fun c : ι → ZMod n ↦ IsNearBlock L k c c₀).card :=
    card_le_card (filter_subset_filter _ (subset_univ s))
  have h2 := card_filter_isNearBlock_le (ι := ι) L k c₀
  exact_mod_cast h1.trans h2

omit [InnerProductSpace ℝ E] in
/-- **The near curl energies count each plaquette at most `3^d` times**. -/
theorem sum_nearCurl_le (L k : ℕ) (A : ι → (ι → ZMod n) → E) (s : Finset (ι → ZMod n)) :
    ∑ c ∈ s, nearCurl L k A c ≤ 3 ^ Fintype.card ι * ∑ μ, ∑ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2 := by
  have h1 : ∀ c, nearCurl L k A c ≤ ∑ μ, ∑ ν, ∑ x,
      (if IsNearBlock L k c (blockCorner L k x) then ‖torusCurl A μ ν x‖ ^ 2 else 0) :=
    fun c ↦ sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ sum_le_sum fun x _ ↦ by
      split_ifs with h h' <;> first | exact le_rfl | exact absurd h.1 h' | positivity
  calc ∑ c ∈ s, nearCurl L k A c ≤ ∑ c ∈ s, ∑ μ, ∑ ν, ∑ x,
        (if IsNearBlock L k c (blockCorner L k x) then ‖torusCurl A μ ν x‖ ^ 2 else 0) :=
        sum_le_sum fun c _ ↦ h1 c
    _ = ∑ μ, ∑ ν, ∑ x, ∑ c ∈ s,
        (if IsNearBlock L k c (blockCorner L k x) then ‖torusCurl A μ ν x‖ ^ 2 else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun ν _ ↦ ?_
        rw [sum_comm]
    _ ≤ ∑ μ, ∑ ν, ∑ x, 3 ^ Fintype.card ι * ‖torusCurl A μ ν x‖ ^ 2 :=
        sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ sum_le_sum fun x _ ↦
          sum_ite_isNearBlock_le L k s _ (by positivity)
    _ = _ := by simp only [mul_sum]

omit [InnerProductSpace ℝ E] in
/-- **The near line energies count each block line sum at most `3^d` times**. -/
theorem sum_nearLine_le (L k : ℕ) (A : ι → (ι → ZMod n) → E) (s : Finset (ι → ZMod n)) :
    ∑ c ∈ s, nearLine L k A c ≤ 3 ^ Fintype.card ι * ∑ μ,
      ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L k c₀ = c₀),
        ‖blockLineSum L k A μ c₀‖ ^ 2 := by
  simp only [nearLine]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun c₀ _ ↦ sum_ite_isNearBlock_le L k s c₀ (by positivity)

end Count

/-! ### The flat slice -/

section Slice

/-- The constant of the flat one-level slice: `glueConst d · 3^d · (2 + localConst d)`. -/
noncomputable def flatSliceConst (d : ℕ) : ℝ := glueConst d * 3 ^ d * (2 + localConst d)

theorem localConst_nonneg (d : ℕ) : 0 ≤ localConst d := by
  unfold localConst; positivity

theorem glueConst_nonneg (d : ℕ) : 0 ≤ glueConst d := by
  unfold glueConst; positivity

theorem flatSliceConst_nonneg (d : ℕ) : 0 ≤ flatSliceConst d := by
  have := localConst_nonneg d
  have := glueConst_nonneg d
  unfold flatSliceConst; positivity

/-- The arithmetic of the flat slice. -/
theorem flatSlice_arith {G K b S T U V W : ℝ} {d : ℕ} (hG : 0 ≤ G) (hK : 0 ≤ K) (hb : 0 < b)
    (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hS : S ≤ (2 + K) * (9 / 16 * b ^ 2) * T + K / b ^ (d + 2) * V)
    (hT : T ≤ 3 ^ d * U) (hV : V ≤ 3 ^ d * W) :
    G * S ≤ G * 3 ^ d * (2 + K) * (b ^ 2 * U + (b ^ (d + 2))⁻¹ * W) := by
  have hbd : 0 < b ^ (d + 2) := pow_pos hb _
  have hinv : 0 ≤ (b ^ (d + 2))⁻¹ := inv_nonneg.2 hbd.le
  have h3 : (0 : ℝ) ≤ 3 ^ d := by positivity
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have h1 : S ≤ (2 + K) * (9 / 16 * b ^ 2) * (3 ^ d * U) +
      K * (b ^ (d + 2))⁻¹ * (3 ^ d * W) := by
    have hS' : K / b ^ (d + 2) * V = K * (b ^ (d + 2))⁻¹ * V := by rw [div_eq_mul_inv]
    have e1 : (2 + K) * (9 / 16 * b ^ 2) * T ≤ (2 + K) * (9 / 16 * b ^ 2) * (3 ^ d * U) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    have e2 : K * (b ^ (d + 2))⁻¹ * V ≤ K * (b ^ (d + 2))⁻¹ * (3 ^ d * W) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    linarith
  refine (mul_le_mul_of_nonneg_left h1 hG).trans ?_
  have e1 : 0 ≤ G * 3 ^ d * b ^ 2 * U := by positivity
  have e2 : 0 ≤ G * 3 ^ d * (b ^ (d + 2))⁻¹ * W := by positivity
  nlinarith [mul_nonneg e1 hK, mul_nonneg e2 hK]

/-- **The flat slice of `1`-forms on the torus** (one level, `3 b < n`, `b = L ^ k`): for every
`1`-form `A` there is a field `Λ` with vanishing sums on every block and
`∑_{μ, x} ‖A μ x - (Λ (x + e μ) - Λ x)‖² ≤
K_d (b² ∑_{μ, ν, x} ‖curl A‖² + b^{-d-2} ∑_{μ, c₀} ‖blockLineSum A μ c₀‖²)`,
`K_d = flatSliceConst d`: the local slices on the cubes of the near blocks
(`exists_sum_block_eq_zero_and_nearError_le`) glued by the bumps of the blocks
(`exists_sum_block_eq_zero_and_sum_norm_sub_grad_sq_le`). -/
theorem exists_sum_block_eq_zero_and_sum_norm_sub_grad_sq_le_curl [FiniteDimensional ℝ E]
    {L k : ℕ} (hL : 0 < L) (hLn : L ^ k ∣ n) (h3 : 3 * L ^ k < n) (A : ι → (ι → ZMod n) → E) :
    ∃ Λ : (ι → ZMod n) → E,
      (∀ c, blockCorner L k c = c →
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c), Λ x = 0) ∧
      ∑ μ, ∑ x, ‖A μ x - (Λ (x + Pi.single μ 1) - Λ x)‖ ^ 2 ≤
        flatSliceConst (Fintype.card ι) *
          (((L ^ k : ℕ) : ℝ) ^ 2 * ∑ μ, ∑ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2 +
            (((L ^ k : ℕ) : ℝ) ^ (Fintype.card ι + 2))⁻¹ * ∑ μ,
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L k c₀ = c₀),
                ‖blockLineSum L k A μ c₀‖ ^ 2) := by
  set d := Fintype.card ι with hd
  set b : ℝ := ((L ^ k : ℕ) : ℝ) with hbdef
  have hb : 0 < b := by rw [hbdef]; exact_mod_cast pow_pos hL k
  set K := localConst d with hK
  have hK0 : 0 ≤ K := localConst_nonneg d
  have hloc : ∀ c, ∃ lam : (ι → ZMod n) → E, blockCorner L k c = c →
      (∀ c₀, blockCorner L k c₀ = c₀ → IsNearBlock L k c c₀ →
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀), lam x = 0) ∧
      nearError L k A c lam ≤ (2 + K) * (((3 * L ^ k : ℕ) : ℝ) ^ 2 / 16 * nearCurl L k A c) +
        K / b ^ (d + 2) * nearLine L k A c := by
    intro c
    by_cases hc : blockCorner L k c = c
    · obtain ⟨lam, h1, h2⟩ := exists_sum_block_eq_zero_and_nearError_le hL hLn h3 hc A
      exact ⟨lam, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hc⟩
  choose lam hlam using hloc
  obtain ⟨Λ, hΛ, hbound⟩ := exists_sum_block_eq_zero_and_sum_norm_sub_grad_sq_le hL hLn A lam
    fun c c₀ hc hc₀ hnear ↦ (hlam c hc).1 c₀ hc₀ hnear
  refine ⟨Λ, hΛ, hbound.trans ?_⟩
  have h9 : ((3 * L ^ k : ℕ) : ℝ) ^ 2 / 16 = 9 / 16 * b ^ 2 := by
    rw [hbdef]; push_cast; ring
  have hsum : ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ blockCorner L k c = c),
      nearError L k A c (lam c) ≤
      (2 + K) * (9 / 16 * b ^ 2) * ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ blockCorner L k c = c),
        nearCurl L k A c + K / b ^ (d + 2) *
          ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ blockCorner L k c = c), nearLine L k A c := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun c hc ↦ ?_
    have := (hlam c (mem_filter.1 hc).2).2
    rw [h9] at this
    linarith
  have hcu := sum_nearCurl_le L k A (univ.filter fun c : ι → ZMod n ↦ blockCorner L k c = c)
  have hli := sum_nearLine_le L k A (univ.filter fun c : ι → ZMod n ↦ blockCorner L k c = c)
  have hcurl0 : 0 ≤ ∑ μ, ∑ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hline0 : 0 ≤ ∑ μ, ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L k c₀ = c₀),
      ‖blockLineSum L k A μ c₀‖ ^ 2 := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [flatSliceConst]
  exact flatSlice_arith (glueConst_nonneg d) hK0 hb hcurl0 hline0 hsum hcu hli

end Slice

/-! ### The colour form -/

section Colour

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

omit [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- The colour field of a difference. -/
theorem euclideanField_sub {X : Type*} (u u' : X × κ → ℂ) (x : X) :
    euclideanField (u - u') x = euclideanField u x - euclideanField u' x := by
  ext i; rfl

/-- **The flat covariant difference** of a colour field: `(D w)(x, μ) = w(x + e μ) - w(x)`. -/
theorem euclideanField_torusDiffMatrix_one_mulVec (w : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n)
    (μ : ι) :
    euclideanField (torusDiffMatrix 1 *ᵥ w) (x, μ) =
      euclideanField w (x + Pi.single μ 1) - euclideanField w x := by
  ext i
  have h := covariantDiffMatrix_mulVec (Pi.single · 1) (fun _ _ ↦ True) 1 w x μ i
  simp only [ite_true] at h
  simp only [euclideanField, PiLp.toLp_apply] at h ⊢
  rw [torusDiffMatrix, h]
  simp

/-- **The flat curl** of the colour form is the curl of the `ℂ^κ`-valued `1`-form:
`(C v)(x, (μ, ν)) = curl A (μ, ν, x)`, `A μ x = v(x, μ)`. -/
theorem euclideanField_covariantCurlMatrix_one_mulVec (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (x : ι → ZMod n) (μ ν : ι) :
    euclideanField (covariantCurlMatrix (Pi.single · 1) 1 *ᵥ v) (x, (μ, ν)) =
      torusCurl (fun μ x ↦ euclideanField v (x, μ)) μ ν x := by
  ext i
  simp only [euclideanField, PiLp.toLp_apply, torusCurl, PiLp.sub_apply]
  rw [covariantCurlMatrix_mulVec, covariantStep_one_mulVec, covariantStep_one_mulVec]

omit [Fintype ι] [NeZero n] [InnerProductSpace ℝ E] in
/-- **Gradients have no curl**: `curl (A - ∇ f) = curl A`. -/
theorem torusCurl_sub_grad (A : ι → (ι → ZMod n) → E) (f : (ι → ZMod n) → E) (μ ν : ι)
    (x : ι → ZMod n) :
    torusCurl (fun μ x ↦ A μ x - (f (x + Pi.single μ 1) - f x)) μ ν x = torusCurl A μ ν x := by
  simp only [torusCurl]
  rw [add_right_comm x (Pi.single μ 1) (Pi.single ν 1)]
  abel

omit [InnerProductSpace ℝ E] in
/-- **Gradients of fields with vanishing block sums have no line sums**:
`blockLineSum (A - ∇ f) = blockLineSum A` on the corners if every block sum of `f` vanishes. -/
theorem blockLineSum_sub_grad {L k : ℕ} (hL : 0 < L) (hLn : L ^ k ∣ n)
    (A : ι → (ι → ZMod n) → E) {f : (ι → ZMod n) → E}
    (hf : ∀ c, blockCorner L k c = c →
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c), f x = 0)
    (μ : ι) {y : ι → ZMod n} (hy : blockCorner L k y = y) :
    blockLineSum L k (fun μ x ↦ A μ x - (f (x + Pi.single μ 1) - f x)) μ y =
      blockLineSum L k A μ y := by
  have h := sum_block_add_sub_sum_block_eq hL hLn A f μ y
  have hy' : blockCorner L k (y + (L ^ k) • (Pi.single μ 1 : ι → ZMod n)) =
      y + (L ^ k) • (Pi.single μ 1 : ι → ZMod n) := by
    rw [blockCorner_add_pow_smul_single hL hLn, hy]
  rw [hf _ hy', hf _ hy, sub_zero] at h
  rw [blockLineSum]
  exact (sub_eq_zero.1 h.symm).symm

omit [DecidableEq κ] in
/-- **The flat line sums** of the colour form are the block line sums of the `ℂ^κ`-valued
`1`-form. -/
theorem levelLineSum_one_eq_blockLineSum (o : List ι) (L k : ℕ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (y : ι → ZMod n) (μ : ι) :
    levelLineSum o L k 1 v y μ = blockLineSum L k (fun μ x ↦ euclideanField v (x, μ)) μ y := by
  simp [levelLineSum, blockLineSum, blockTransport, lineTransport]

omit [NeZero n] [DecidableEq κ] in
/-- The squared norm of a vector of colours is the sum of the squared norms of its colour field. -/
theorem sum_norm_sq_eq_sum_norm_euclideanField_sq {X : Type*} [Fintype X] (u : X × κ → ℂ) :
    ∑ b, ‖u b‖ ^ 2 = ∑ x, ‖euclideanField u x‖ ^ 2 := by
  rw [← Matrix.re_star_dotProduct_self, re_star_dotProduct_self_eq_sum_norm_euclideanField_sq]


omit [DecidableEq κ] in
/-- The squared norm of a `1`-form is the sum over the directions and sites of its colour field. -/
theorem sum_norm_sq_eq_sum_norm_link_sq (u : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ b, ‖u b‖ ^ 2 = ∑ μ, ∑ x, ‖euclideanField u (x, μ)‖ ^ 2 := by
  rw [sum_norm_sq_eq_sum_norm_euclideanField_sq, Fintype.sum_prod_type, sum_comm]

omit [DecidableEq κ] in
/-- The squared norm of a plaquette field is the sum over the orientations and sites of its colour
field. -/
theorem sum_norm_sq_eq_sum_norm_plaquette_sq (u : ((ι → ZMod n) × (ι × ι)) × κ → ℂ) :
    ∑ p, ‖u p‖ ^ 2 = ∑ μ, ∑ ν, ∑ x, ‖euclideanField u (x, (μ, ν))‖ ^ 2 := by
  rw [sum_norm_sq_eq_sum_norm_euclideanField_sq, Fintype.sum_prod_type, sum_comm,
    Fintype.sum_prod_type]

/-- **The flat slice in the colour form** (one level, `3 b < n`, `b = L ^ k`, `U = 1`): for every
`1`-form `v` there is a gauge function `w` with vanishing block sums and
`‖v - D w‖² ≤ K_d (b² ‖C (v - D w)‖² + b^{-d-2} ∑_{y, μ} ‖Q_k (v - D w)(y, μ)‖²)`,
`D = torusDiffMatrix 1`, `C` the flat curl, `Q_k = levelLineSum o L k 1` the line sums of the
blocks, `K_d = flatSliceConst d`. -/
theorem exists_sum_euclideanField_eq_zero_and_sum_norm_sub_torusDiffMatrix_sq_le {L k : ℕ}
    (hL : 0 < L) (hLn : L ^ k ∣ n) (h3 : 3 * L ^ k < n) (o : List ι)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∃ w : (ι → ZMod n) × κ → ℂ,
      (∀ c, blockCorner L k c = c →
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c), euclideanField w x = 0) ∧
      ∑ b, ‖(v - torusDiffMatrix 1 *ᵥ w) b‖ ^ 2 ≤ flatSliceConst (Fintype.card ι) *
        (((L ^ k : ℕ) : ℝ) ^ 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ
              (v - torusDiffMatrix 1 *ᵥ w)) p‖ ^ 2 +
          (((L ^ k : ℕ) : ℝ) ^ (Fintype.card ι + 2))⁻¹ *
            ∑ y ∈ univ.filter (fun y : ι → ZMod n ↦ blockCorner L k y = y), ∑ μ,
              ‖levelLineSum o L k 1 (v - torusDiffMatrix 1 *ᵥ w) y μ‖ ^ 2) := by
  classical
  obtain ⟨Λ, hΛ, hbd⟩ := exists_sum_block_eq_zero_and_sum_norm_sub_grad_sq_le_curl hL hLn h3
    (fun μ x ↦ euclideanField v (x, μ))
  have hw : ∀ x, euclideanField (fun p : (ι → ZMod n) × κ ↦ Λ p.1 p.2) x = Λ x :=
    fun x ↦ by ext; rfl
  refine ⟨fun p ↦ Λ p.1 p.2, fun c hc ↦ by simp only [hw]; exact hΛ c hc, ?_⟩
  have hd : ∀ μ x, euclideanField (v - torusDiffMatrix 1 *ᵥ fun p ↦ Λ p.1 p.2) (x, μ) =
      euclideanField v (x, μ) - (Λ (x + Pi.single μ 1) - Λ x) := fun μ x ↦ by
    rw [euclideanField_sub, euclideanField_torusDiffMatrix_one_mulVec, hw, hw]
  have hfun : (fun μ x ↦ euclideanField (v - torusDiffMatrix 1 *ᵥ fun p ↦ Λ p.1 p.2) (x, μ)) =
      fun μ x ↦ euclideanField v (x, μ) - (Λ (x + Pi.single μ 1) - Λ x) :=
    funext fun μ ↦ funext fun x ↦ hd μ x
  have e1 : ∑ b, ‖(v - torusDiffMatrix 1 *ᵥ fun p ↦ Λ p.1 p.2) b‖ ^ 2 =
      ∑ μ, ∑ x, ‖euclideanField v (x, μ) - (Λ (x + Pi.single μ 1) - Λ x)‖ ^ 2 := by
    rw [sum_norm_sq_eq_sum_norm_link_sq]
    simp only [hd]
  have e2 : ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ
        (v - torusDiffMatrix 1 *ᵥ fun p ↦ Λ p.1 p.2)) p‖ ^ 2 =
      ∑ μ, ∑ ν, ∑ x, ‖torusCurl (fun μ x ↦ euclideanField v (x, μ)) μ ν x‖ ^ 2 := by
    rw [sum_norm_sq_eq_sum_norm_plaquette_sq]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ sum_congr rfl fun x _ ↦ ?_
    rw [euclideanField_covariantCurlMatrix_one_mulVec, hfun]
    exact congrArg (‖·‖ ^ 2) (torusCurl_sub_grad (fun μ x ↦ euclideanField v (x, μ)) Λ μ ν x)
  have e3 : ∑ y ∈ univ.filter (fun y : ι → ZMod n ↦ blockCorner L k y = y), ∑ μ,
      ‖levelLineSum o L k 1 (v - torusDiffMatrix 1 *ᵥ fun p ↦ Λ p.1 p.2) y μ‖ ^ 2 =
      ∑ μ, ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L k c₀ = c₀),
        ‖blockLineSum L k (fun μ x ↦ euclideanField v (x, μ)) μ c₀‖ ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun y hy ↦ ?_
    rw [levelLineSum_one_eq_blockLineSum, hfun]
    exact congrArg (‖·‖ ^ 2) (blockLineSum_sub_grad hL hLn (fun μ x ↦ euclideanField v (x, μ))
      hΛ μ (mem_filter.1 hy).2)
  rw [e1, e2, e3]
  exact hbd

omit [Fintype κ] [DecidableEq κ] in
/-- **The bonds of the uniform geometry** are those of level `k` from the corners. -/
theorem isLevelBond_univ_const_univ_iff (L k j : ℕ) (y : ι → ZMod n) (μ : ι) :
    IsLevelBond univ L k (fun _ ↦ (univ : Finset (ι → ZMod n))) j y μ ↔
      j = k ∧ blockCorner L k y = y := by
  constructor
  · rintro ⟨h1, -, -, h4, -⟩
    rw [layer_const_univ, layer_const_univ] at h4
    have hj : j = k := by rcases h4 with h | h <;> exact h.symm
    subst hj
    exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h1⟩
    exact ⟨h1, fun x _ ↦ (layer_const_univ _ x).le, fun x _ ↦ (layer_const_univ _ x).le,
      Or.inl (layer_const_univ _ y), Or.inl (mem_univ y)⟩

omit [DecidableEq κ] in
/-- **The averaging energy on the uniform geometry** (CMP 99 (3.16), every domain the torus): the
bonds of level `k` from the corners, `lineAverageEnergy = a ℓ^{-d-4} ∑_{y, μ} ‖Q_k v (y, μ)‖²`. -/
theorem lineAverageEnergy_univ_const_univ (o : List ι) (L k : ℕ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (a : ℝ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    lineAverageEnergy univ o L k (fun _ ↦ (univ : Finset (ι → ZMod n))) U a v =
      levelBondWeight (Fintype.card ι) L k a *
        ∑ y ∈ univ.filter (fun y : ι → ZMod n ↦ blockCorner L k y = y), ∑ μ,
          ‖levelLineSum o L k U v y μ‖ ^ 2 := by
  rw [lineAverageEnergy, sum_range_succ, sum_eq_zero fun j hj ↦ sum_eq_zero fun y _ ↦
    sum_eq_zero fun μ _ ↦ ite_eq_right fun h ↦ by
      have := ((isLevelBond_univ_const_univ_iff L k j y μ).1 h).1
      rw [mem_range] at hj
      omega, zero_add, sum_filter, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases hy : blockCorner L k y = y
  · rw [ite_eq_left hy, mul_sum]
    exact sum_congr rfl fun μ _ ↦
      ite_eq_left ((isLevelBond_univ_const_univ_iff L k k y μ).2 ⟨rfl, hy⟩)
  · rw [ite_eq_right hy, mul_zero]
    exact sum_eq_zero fun μ _ ↦ ite_eq_right fun h ↦
      hy ((isLevelBond_univ_const_univ_iff L k k y μ).1 h).2

/-- The arithmetic of the weighted flat slice. -/
theorem flatSlice_div_arith {K b X Y Z a : ℝ} {d : ℕ} (hK : 0 ≤ K) (hb : 0 < b) (ha : 0 < a)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : Z ≤ K * (b ^ 2 * X + (b ^ (d + 2))⁻¹ * Y)) :
    (b ^ 2)⁻¹ * Z ≤ K * max 1 a⁻¹ * (X + a / b ^ (d + 4) * Y) := by
  have hb0 : b ≠ 0 := hb.ne'
  have ha0 : a ≠ 0 := ha.ne'
  have h1 : (b ^ 2)⁻¹ * Z ≤ K * (X + (b ^ (d + 4))⁻¹ * Y) := by
    have e : (b ^ 2)⁻¹ * (K * (b ^ 2 * X + (b ^ (d + 2))⁻¹ * Y)) =
        K * (X + (b ^ (d + 4))⁻¹ * Y) := by
      field_simp
      ring
    calc (b ^ 2)⁻¹ * Z ≤ (b ^ 2)⁻¹ * (K * (b ^ 2 * X + (b ^ (d + 2))⁻¹ * Y)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := e
  rw [mul_assoc]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
  have hm1 : 1 ≤ max 1 a⁻¹ := le_max_left _ _
  have hm2 : a⁻¹ ≤ max 1 a⁻¹ := le_max_right _ _
  have e : (b ^ (d + 4))⁻¹ * Y = a⁻¹ * (a / b ^ (d + 4) * Y) := by
    field_simp
  have hY' : 0 ≤ a / b ^ (d + 4) * Y := by positivity
  rw [e, mul_add]
  nlinarith [mul_le_mul_of_nonneg_right hm1 hX, mul_le_mul_of_nonneg_right hm2 hY']

/-- **The flat slice in the weighted norm** (one level, `3 ℓ < n`, `ℓ = L ^ k`, `U = 1`, `a > 0`):
the hypothesis `hP` of `Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect` on the uniform geometry at
the flat field. For every `1`-form `v` there is a gauge function `w` with vanishing cell sums
(`N(Q')` of CMP 99 (3.21)) and
`∑ ℓ^{-2} ‖v - D w‖² ≤ K_d max(1, a⁻¹) (‖C (v - D w)‖² + lineAverageEnergy (v - D w))`,
`lineAverageEnergy` the averaging energy of CMP 99 (3.16). -/
theorem exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le {L k : ℕ}
    (hL : 0 < L) (hLn : L ^ k ∣ n) (h3 : 3 * L ^ k < n) (o : List ι) {a : ℝ} (ha : 0 < a)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∃ w : (ι → ZMod n) × κ → ℂ,
      (∀ c, layerCorner L k (fun _ ↦ (univ : Finset (ι → ZMod n))) c = c →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k (fun _ ↦ univ) x = c),
          euclideanField w x = 0) ∧
      ∑ b, (layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod n))) b.1.1 ^ 2)⁻¹ *
          ‖(v - torusDiffMatrix 1 *ᵥ w) b‖ ^ 2 ≤
        flatSliceConst (Fintype.card ι) * max 1 a⁻¹ *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ
                (v - torusDiffMatrix 1 *ᵥ w)) p‖ ^ 2 +
            lineAverageEnergy univ o L k (fun _ ↦ univ) 1 a (v - torusDiffMatrix 1 *ᵥ w)) := by
  obtain ⟨w, hw, hbd⟩ :=
    exists_sum_euclideanField_eq_zero_and_sum_norm_sub_torusDiffMatrix_sq_le hL hLn h3 o v
  refine ⟨w, fun c hc ↦ ?_, ?_⟩
  · simp only [layerCorner_const_univ] at hc ⊢
    exact hw c hc
  have hs : ∀ x : ι → ZMod n,
      layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod n))) x = ((L ^ k : ℕ) : ℝ) := by
    intro x; rw [layerScale, layer_const_univ]; exact (Nat.cast_pow L k).symm
  simp only [hs]
  rw [← mul_sum, lineAverageEnergy_univ_const_univ, levelBondWeight]
  have hb : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hL k
  have hLk : ((L : ℝ) ^ k) = ((L ^ k : ℕ) : ℝ) := (Nat.cast_pow L k).symm
  rw [hLk]
  exact flatSlice_div_arith (flatSliceConst_nonneg _) hb ha
    (sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) hbd

end Colour

end LatticeGauge.Multiscale
