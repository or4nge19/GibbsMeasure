/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MeanDomain
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesMean
public import GibbsMeasure.Mathlib.Analysis.Normed.Ring.SubOne

/-!
# The domain `𝒪'_c` of the complex block average near the identity

YM3/YM3_main.tex @5d883a6: the complex branch (I-3-53, L1101–1110) is defined on `𝒪'_c`, and
prop:flat-complex-averaging (i) (L18799–18810) asserts that the complex averages exist for bare
fields `e^{iηA'}` with `‖A'‖_∞` small. This file proves the quantitative one-step membership at
an explicit radius, for every field of units of a C⋆-algebra:

* `norm_coe_pathHolonomy_units_sub_one_le`: if every link and its inverse are within `δ` of `1`,
  the transport along a word of length `ℓ` and its inverse are within `(1 + δ)^ℓ - 1` of `1`;
* `mem_complexBlockAverageDomain_of_norm_sub_one_le`: if moreover
  `(1 + δ)^{2(dL + L)} < 41/40` (`d` the number of directions), the field lies in `𝒪'_c` for
  every coarse link `c`: the contour families have diameter `< 1/40` (I-3-26), and the loop
  `W_x` is within distance `1` of `1`, by (I-3-31) for both endpoint means
  (`NormedSpace.exists_units_lieExpMean_top`).

The source's uniform constants of prop:flat-complex-averaging (the bounds on `B_n` and on the
straightened iterates over all levels) are not proved here.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

section Path

variable {X ι A : Type*} [AddCommGroup X] (e : ι → X) [NormedRing A]

/-- **The transport along a word stays near `1`**: if every link and its inverse are within `δ`
of `1`, the transport along a word of length `ℓ` and its inverse are within `(1 + δ)^ℓ - 1`. -/
theorem norm_coe_pathHolonomy_units_sub_one_le (U : LatticeLink X ι → Aˣ) {δ : ℝ}
    (hU : ∀ l, ‖(U l : A) - 1‖ ≤ δ ∧ ‖(↑(U l)⁻¹ : A) - 1‖ ≤ δ) (x : X) (w : List (ι × Bool)) :
    ‖((pathHolonomy e U x w : Aˣ) : A) - 1‖ ≤ (1 + δ) ^ w.length - 1 ∧
      ‖(↑(pathHolonomy e U x w)⁻¹ : A) - 1‖ ≤ (1 + δ) ^ w.length - 1 := by
  induction w generalizing x with
  | nil => simp [pathHolonomy_nil]
  | cons s w ih =>
    obtain ⟨h1, h2⟩ := ih (stepTarget e x s)
    have hst : ‖((stepTransport e U x s : Aˣ) : A) - 1‖ ≤ δ ∧
        ‖(↑(stepTransport e U x s)⁻¹ : A) - 1‖ ≤ δ := by
      obtain ⟨μ, _ | _⟩ := s
      · simpa [stepTransport, and_comm] using hU ⟨x - e μ, μ⟩
      · simpa [stepTransport] using hU ⟨x, μ⟩
    rw [pathHolonomy_cons, List.length_cons, pow_succ']
    constructor
    · rw [Units.val_mul]
      refine (norm_mul_sub_one_le_mul_one_add hst.1 h1).trans (le_of_eq ?_)
      ring
    · rw [mul_inv_rev, Units.val_mul]
      refine (norm_mul_sub_one_le_mul_one_add h2 hst.2).trans (le_of_eq ?_)
      ring

/-- **The relative transport of two words**: `‖V_w V_{w'}⁻¹ - 1‖ ≤ (1 + δ)^{ℓ + ℓ'} - 1`. -/
theorem norm_coe_pathHolonomy_units_mul_inv_sub_one_le (U : LatticeLink X ι → Aˣ) {δ : ℝ}
    (hU : ∀ l, ‖(U l : A) - 1‖ ≤ δ ∧ ‖(↑(U l)⁻¹ : A) - 1‖ ≤ δ) (x : X)
    (w w' : List (ι × Bool)) :
    ‖((pathHolonomy e U x w * (pathHolonomy e U x w')⁻¹ : Aˣ) : A) - 1‖ ≤
      (1 + δ) ^ (w.length + w'.length) - 1 := by
  rw [Units.val_mul, pow_add]
  exact (norm_mul_sub_one_le_mul_one_add (norm_coe_pathHolonomy_units_sub_one_le e U hU x w).1
    (norm_coe_pathHolonomy_units_sub_one_le e U hU x w').2).trans (le_of_eq (by ring))

end Path

section Loop

variable {X ι A : Type*} [AddCommGroup X] (e : ι → X) [Fintype ι] [DecidableEq ι]
  [CStarAlgebra A] [Nontrivial A] (L : ℕ)

/-- **The contour mean is near its axial member** (YM3 (I-3-31) for the averaged contour
variable (I-3-48)): if the links and their inverses are within `δ` of `1`, every contour of the
offset `m` has at most `K` steps and `d = (1 + δ)^{2K} - 1 ≤ 1/40`, the mean is a unit `u` with
`‖V_{Γ₀} u⁻¹ - 1‖ ≤ 4 d` at the axial contour `Γ₀`. -/
theorem exists_units_complexContourMean {U : LatticeLink X ι → Aˣ} {δ : ℝ}
    (hU : ∀ l, ‖(U l : A) - 1‖ ≤ δ ∧ ‖(↑(U l)⁻¹ : A) - 1‖ ≤ δ) (hδ0 : 0 ≤ δ) {K : ℕ}
    {m : ι → ℤ} (hlen : ∀ Γ ∈ contourFamily m, Γ.length ≤ K)
    (hdd : (1 + δ) ^ (2 * K) - 1 ≤ 1 / 40) (z : X) :
    ∃ u : Aˣ, (u : A) = complexContourMean e U z m ∧
      ‖((pathHolonomy e U z (axialWord (Finset.univ : Finset ι).toList m) : Aˣ) : A) * ↑u⁻¹ -
        1‖ ≤ 4 * ((1 + δ) ^ (2 * K) - 1) := by
  let Γ₀ : contourFamily m :=
    ⟨axialWord (Finset.univ : Finset ι).toList m, axialWord_mem_contourFamily m⟩
  have hfam (Γ : contourFamily m) :
      ‖((pathHolonomy e U z Γ : Aˣ) : A) * ↑(pathHolonomy e U z Γ₀)⁻¹ - 1‖ ≤
        (1 + δ) ^ (2 * K) - 1 := by
    have h := norm_coe_pathHolonomy_units_mul_inv_sub_one_le e U hU z Γ Γ₀
    rw [Units.val_mul] at h
    refine h.trans (sub_le_sub_right (pow_le_pow_right₀ (by linarith) ?_) 1)
    have := hlen Γ Γ.2
    have := hlen Γ₀ Γ₀.2
    omega
  obtain ⟨u, hu, hb, -⟩ := exists_units_lieExpMean_top
    (fun Γ : contourFamily m ↦ pathHolonomy e U z Γ) Γ₀ hdd hfam
  exact ⟨u, hu, hb Γ₀⟩

/-- **The loop `W_x` of the complex branch is near `1`** (YM3 I-3-41 at complex fields): if the
links and their inverses are within `δ` of `1`, every contour of the offset `m` has at most `K`
steps and `(1 + δ)^{2K + 2L} ≤ 41/40`, then with `d = (1 + δ)^{2K} - 1`,
`‖W_x - 1‖ ≤ (1 + 4d) / (1 - 4d) · (1 + δ)^{2K + 2L} - 1`: by (I-3-31) both endpoint means are
within `4 d` of their axial members. -/
theorem norm_complexBlockLoop_sub_one_le {U : LatticeLink X ι → Aˣ} {δ : ℝ}
    (hU : ∀ l, ‖(U l : A) - 1‖ ≤ δ ∧ ‖(↑(U l)⁻¹ : A) - 1‖ ≤ δ) {K : ℕ} {m : ι → ℤ}
    (hlen : ∀ Γ ∈ contourFamily m, Γ.length ≤ K) (hq : (1 + δ) ^ (2 * K + 2 * L) ≤ 41 / 40)
    (y : X) (μ : ι) :
    ‖complexBlockLoop e L U y μ m - 1‖ ≤
      (1 + 4 * ((1 + δ) ^ (2 * K) - 1)) / (1 - 4 * ((1 + δ) ^ (2 * K) - 1)) *
        (1 + δ) ^ (2 * K + 2 * L) - 1 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hU ⟨y, μ⟩).1
  have hP1 : 1 ≤ 1 + δ := by linarith
  have hmono {a b : ℕ} (h : a ≤ b) : (1 + δ) ^ a ≤ (1 + δ) ^ b := pow_le_pow_right₀ hP1 h
  have hdd : (1 + δ) ^ (2 * K) - 1 ≤ 1 / 40 := by
    have := hmono (show 2 * K ≤ 2 * K + 2 * L by omega)
    linarith
  obtain ⟨u₁, hu₁, hb₁⟩ := exists_units_complexContourMean e hU hδ0 hlen hdd y
  obtain ⟨u₂, hu₂, hb₂⟩ := exists_units_complexContourMean e hU hδ0 hlen hdd (y + L • e μ)
  let Γ₀ : List (ι × Bool) := axialWord (Finset.univ : Finset ι).toList m
  have hΓ₀ : Γ₀ ∈ contourFamily m := axialWord_mem_contourFamily m
  let V := pathHolonomy e U y Γ₀
  let V' := pathHolonomy e U (y + L • e μ) Γ₀
  let S' := pathHolonomy e U (y + ∑ ν, m ν • e ν) (List.replicate L (μ, true))
  let S := pathHolonomy e U y (List.replicate L (μ, true))
  let E₁ : Aˣ := V * u₁⁻¹
  let E₂ : Aˣ := V' * u₂⁻¹
  have hloop : complexBlockLoop e L U y μ m =
      ((E₁⁻¹ * V * S' * V'⁻¹ * E₂ * S⁻¹ : Aˣ) : A) := by
    have hu : E₁⁻¹ * V * S' * V'⁻¹ * E₂ * S⁻¹ = u₁ * S' * u₂⁻¹ * S⁻¹ := by
      simp only [E₁, E₂]
      group
    rw [hu]
    unfold complexBlockLoop
    rw [← hu₁, ← hu₂, Ring.inverse_unit]
    simp only [Units.val_mul, S', S]
  rw [hloop]
  simp only [Units.val_mul]
  set d := (1 + δ) ^ (2 * K) - 1 with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith [one_le_pow₀ (n := 2 * K) hP1]
  have h1 : ‖(↑E₁⁻¹ : A) - 1‖ ≤ 4 * d / (1 - 4 * d) :=
    Units.norm_inv_sub_one_le E₁ hb₁ (by linarith)
  have hV := norm_coe_pathHolonomy_units_sub_one_le e U hU y Γ₀
  have hV' := norm_coe_pathHolonomy_units_sub_one_le e U hU (y + L • e μ) Γ₀
  have hS' := norm_coe_pathHolonomy_units_sub_one_le e U hU (y + ∑ ν, m ν • e ν)
    (List.replicate L (μ, true))
  have hS := norm_coe_pathHolonomy_units_sub_one_le e U hU y (List.replicate L (μ, true))
  rw [List.length_replicate] at hS' hS
  have hK := hmono (hlen Γ₀ hΓ₀)
  have h2 : ‖(V : A) - 1‖ ≤ (1 + δ) ^ K - 1 := hV.1.trans (by linarith)
  have h4 : ‖(↑V'⁻¹ : A) - 1‖ ≤ (1 + δ) ^ K - 1 := hV'.2.trans (by linarith)
  have h5 : ‖(E₂ : A) - 1‖ ≤ 4 * d := hb₂
  have c1 := norm_mul_sub_one_le_mul_one_add h1 h2
  have c2 := norm_mul_sub_one_le_mul_one_add c1 hS'.1
  have c3 := norm_mul_sub_one_le_mul_one_add c2 h4
  have c4 := norm_mul_sub_one_le_mul_one_add c3 h5
  have hchain := norm_mul_sub_one_le_mul_one_add c4 hS.2
  refine hchain.trans (le_of_eq ?_)
  have he : (1 + δ) ^ (2 * K + 2 * L) = (1 + δ) ^ K * (1 + δ) ^ K *
      ((1 + δ) ^ L * (1 + δ) ^ L) := by
    rw [pow_add, two_mul, two_mul, pow_add, pow_add]
  have hne : 1 - 4 * d ≠ 0 := by linarith
  rw [he]
  field_simp
  ring

/-- The loop bound with the printed threshold: `‖W_x - 1‖ ≤ (11/9) (1 + δ)^{2K + 2L} - 1`. -/
theorem norm_complexBlockLoop_sub_one_le_eleven_ninths {U : LatticeLink X ι → Aˣ} {δ : ℝ}
    (hU : ∀ l, ‖(U l : A) - 1‖ ≤ δ ∧ ‖(↑(U l)⁻¹ : A) - 1‖ ≤ δ) {K : ℕ} {m : ι → ℤ}
    (hlen : ∀ Γ ∈ contourFamily m, Γ.length ≤ K) (hq : (1 + δ) ^ (2 * K + 2 * L) ≤ 41 / 40)
    (y : X) (μ : ι) :
    ‖complexBlockLoop e L U y μ m - 1‖ ≤ 11 / 9 * (1 + δ) ^ (2 * K + 2 * L) - 1 := by
  refine (norm_complexBlockLoop_sub_one_le e L hU hlen hq y μ).trans ?_
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hU ⟨y, μ⟩).1
  have hP1 : 1 ≤ 1 + δ := by linarith
  have h2K := pow_le_pow_right₀ hP1 (show 2 * K ≤ 2 * K + 2 * L by omega)
  have h1 : 1 ≤ (1 + δ) ^ (2 * K) := one_le_pow₀ hP1
  have hfrac : (1 + 4 * ((1 + δ) ^ (2 * K) - 1)) / (1 - 4 * ((1 + δ) ^ (2 * K) - 1)) ≤
      11 / 9 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have := mul_le_mul_of_nonneg_right hfrac (by positivity : 0 ≤ (1 + δ) ^ (2 * K + 2 * L))
  linarith

/-- `‖W_x - 1‖ < 1` under the hypotheses of `norm_complexBlockLoop_sub_one_le`. -/
theorem norm_complexBlockLoop_sub_one_lt {U : LatticeLink X ι → Aˣ} {δ : ℝ}
    (hU : ∀ l, ‖(U l : A) - 1‖ ≤ δ ∧ ‖(↑(U l)⁻¹ : A) - 1‖ ≤ δ) {K : ℕ} {m : ι → ℤ}
    (hlen : ∀ Γ ∈ contourFamily m, Γ.length ≤ K) (hq : (1 + δ) ^ (2 * K + 2 * L) ≤ 41 / 40)
    (y : X) (μ : ι) : ‖complexBlockLoop e L U y μ m - 1‖ < 1 :=
  (norm_complexBlockLoop_sub_one_le_eleven_ninths e L hU hlen hq y μ).trans_lt (by linarith)

end Loop


section Average

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The block average `L^{-d} ∑_{m ∈ B} f m` of a family bounded by `B ≥ 0` is bounded by `B`
(`#B = L^d`, `card_blockOffsets`). -/
theorem norm_inv_pow_smul_sum_blockOffsets_le {L : ℕ} {f : (ι → ℤ) → E} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), ‖f m‖ ≤ B) :
    ‖((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), f m‖ ≤ B := by
  rw [norm_smul, norm_inv, norm_pow, Real.norm_natCast]
  have hsum := norm_sum_le_of_le (blockOffsets L : Finset (ι → ℤ)) hf
  rw [Finset.sum_const, card_blockOffsets, nsmul_eq_mul] at hsum
  push_cast at hsum
  rcases eq_or_ne ((L : ℝ) ^ Fintype.card ι) 0 with h0 | h0
  · rw [h0, inv_zero, zero_mul]
    exact hB
  · rw [inv_mul_le_iff₀ (lt_of_le_of_ne (by positivity) h0.symm)]
    exact hsum

end Average

section Pair

variable {X ι A : Type*} [AddCommGroup X] (e : ι → X) [Fintype ι] [DecidableEq ι]
  [CStarAlgebra A] [Nontrivial A]

omit [AddCommGroup X] [Fintype ι] [DecidableEq ι] [Nontrivial A] in
/-- **A perturbed field stays near `1`**: if the links of `W` and their inverses are within `δ`
of `1` and `‖Z‖ ≤ ρ`, the links of `e^{iZ} W` and their inverses are within `e^ρ (1 + δ) - 1`. -/
theorem norm_coe_expField_mul_sub_one_le {W : LatticeLink X ι → Aˣ} {Z : LatticeLink X ι → A}
    {δ ρ : ℝ} (hW : ∀ l, ‖(W l : A) - 1‖ ≤ δ ∧ ‖(↑(W l)⁻¹ : A) - 1‖ ≤ δ)
    (hZ : ∀ l, ‖Z l‖ ≤ ρ) (l : LatticeLink X ι) :
    ‖((expField Z * W) l : A) - 1‖ ≤ Real.exp ρ * (1 + δ) - 1 ∧
      ‖(↑((expField Z * W) l)⁻¹ : A) - 1‖ ≤ Real.exp ρ * (1 + δ) - 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hn : ‖Complex.I • Z l‖ ≤ ρ := by rw [norm_smul, Complex.norm_I, one_mul]; exact hZ l
  have h1 : ‖(expField Z l : A) - 1‖ ≤ Real.exp ρ - 1 := by
    rw [coe_expField]
    exact (norm_exp_sub_one_le _).trans (by linarith [Real.exp_le_exp.2 hn])
  have h2 : ‖(↑(expField Z l)⁻¹ : A) - 1‖ ≤ Real.exp ρ - 1 := by
    rw [coe_expField_inv]
    refine (norm_exp_sub_one_le _).trans ?_
    rw [norm_neg]
    linarith [Real.exp_le_exp.2 hn]
  rw [Pi.mul_apply, mul_inv_rev, Units.val_mul, Units.val_mul]
  exact ⟨(norm_mul_sub_one_le_mul_one_add h1 (hW l).1).trans (le_of_eq (by ring)),
    (norm_mul_sub_one_le_mul_one_add (hW l).2 h2).trans (le_of_eq (by ring))⟩

/-- **Two contour means of nearby fields**: with `d = (1 + δ)^{2K} - 1`,
`d' = (1 + δ')^{2K} - 1 ≤ 1/40` (and `d ≤ 1/40`),
`‖𝐌(U') 𝐌(U)⁻¹ - 1‖ ≤ (1 + 4d) / (1 - 4d') · (1 + δ')^K (1 + δ)^K - 1`, by (I-3-31) for both
means at the axial contour. This bounds the argument of the straightening angle
(eq:straightening-maps, YM3 L18741–18742). -/
theorem norm_complexContourMean_mul_inverse_sub_one_le {U U' : LatticeLink X ι → Aˣ}
    {δ δ' : ℝ} (hU : ∀ l, ‖(U l : A) - 1‖ ≤ δ ∧ ‖(↑(U l)⁻¹ : A) - 1‖ ≤ δ)
    (hU' : ∀ l, ‖(U' l : A) - 1‖ ≤ δ' ∧ ‖(↑(U' l)⁻¹ : A) - 1‖ ≤ δ') (hδ0 : 0 ≤ δ)
    (hδ0' : 0 ≤ δ') {K : ℕ} {m : ι → ℤ} (hlen : ∀ Γ ∈ contourFamily m, Γ.length ≤ K)
    (hdd : (1 + δ) ^ (2 * K) - 1 ≤ 1 / 40) (hdd' : (1 + δ') ^ (2 * K) - 1 ≤ 1 / 40) (z : X) :
    ‖complexContourMean e U' z m * Ring.inverse (complexContourMean e U z m) - 1‖ ≤
      (1 + 4 * ((1 + δ) ^ (2 * K) - 1)) / (1 - 4 * ((1 + δ') ^ (2 * K) - 1)) *
        ((1 + δ') ^ K * (1 + δ) ^ K) - 1 := by
  obtain ⟨u, hu, hb⟩ := exists_units_complexContourMean e hU hδ0 hlen hdd z
  obtain ⟨u', hu', hb'⟩ := exists_units_complexContourMean e hU' hδ0' hlen hdd' z
  let Γ₀ : List (ι × Bool) := axialWord (Finset.univ : Finset ι).toList m
  have hΓ₀ : Γ₀ ∈ contourFamily m := axialWord_mem_contourFamily m
  let V := pathHolonomy e U z Γ₀
  let V' := pathHolonomy e U' z Γ₀
  let E : Aˣ := V * u⁻¹
  let E' : Aˣ := V' * u'⁻¹
  have hval : complexContourMean e U' z m * Ring.inverse (complexContourMean e U z m) =
      ((E'⁻¹ * V' * V⁻¹ * E : Aˣ) : A) := by
    have h : E'⁻¹ * V' * V⁻¹ * E = u' * u⁻¹ := by
      simp only [E, E']
      group
    rw [h, ← hu, ← hu', Ring.inverse_unit, Units.val_mul]
  rw [hval]
  simp only [Units.val_mul]
  set d := (1 + δ) ^ (2 * K) - 1 with hd
  set d' := (1 + δ') ^ (2 * K) - 1 with hd'
  have h1 : ‖(↑E'⁻¹ : A) - 1‖ ≤ 4 * d' / (1 - 4 * d') :=
    Units.norm_inv_sub_one_le E' hb' (by linarith)
  have hP : 1 ≤ 1 + δ := by linarith
  have hP' : 1 ≤ 1 + δ' := by linarith
  have h2 : ‖(V' : A) - 1‖ ≤ (1 + δ') ^ K - 1 :=
    (norm_coe_pathHolonomy_units_sub_one_le e U' hU' z Γ₀).1.trans
      (by linarith [pow_le_pow_right₀ hP' (hlen Γ₀ hΓ₀)])
  have h3 : ‖(↑V⁻¹ : A) - 1‖ ≤ (1 + δ) ^ K - 1 :=
    (norm_coe_pathHolonomy_units_sub_one_le e U hU z Γ₀).2.trans
      (by linarith [pow_le_pow_right₀ hP (hlen Γ₀ hΓ₀)])
  have h4 : ‖(E : A) - 1‖ ≤ 4 * d := hb
  have c1 := norm_mul_sub_one_le_mul_one_add h1 h2
  have c2 := norm_mul_sub_one_le_mul_one_add c1 h3
  have c3 := norm_mul_sub_one_le_mul_one_add c2 h4
  refine c3.trans (le_of_eq ?_)
  have hne : 1 - 4 * d' ≠ 0 := by linarith
  field_simp
  ring

end Pair

section Torus

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Nontrivial A] {L N : ℕ}

/-- A contour of a block offset has at most `d L` steps. -/
theorem length_le_of_mem_contourFamily_blockOffsets {m : ι → ℤ} (hm : m ∈ blockOffsets L)
    {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily m) : Γ.length ≤ Fintype.card ι * L := by
  rw [length_of_mem_contourFamily hΓ]
  calc ∑ μ, (m μ).natAbs ≤ ∑ _μ : ι, L := Finset.sum_le_sum fun μ _ ↦ by
        have h := (mem_blockOffsets.1 hm) μ
        omega
    _ = Fintype.card ι * L := by simp

/-- **The complex block average is defined near the identity** (YM3 I-3-53 on `𝒪'_c`, the
one-step case of prop:flat-complex-averaging (i)): a field of units whose links and their
inverses are within `δ` of `1`, with `(1 + δ)^{2(dL + L)} < 41/40`, lies in `𝒪'_c` for every
coarse link `c`. -/
theorem mem_complexBlockAverageDomain_of_norm_sub_one_le
    {U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ} {δ : ℝ}
    (hU : ∀ l, ‖(U l : A) - 1‖ ≤ δ ∧ ‖(↑(U l)⁻¹ : A) - 1‖ ≤ δ)
    (hδ : (1 + δ) ^ (2 * (Fintype.card ι * L + L)) < 41 / 40)
    (c : LatticeLink (ι → ZMod N) ι) : U ∈ complexBlockAverageDomain A L N c := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hU ⟨0, c.dir⟩).1
  have hP1 : 1 ≤ 1 + δ := by linarith
  have hmono {a b : ℕ} (h : a ≤ b) : (1 + δ) ^ a ≤ (1 + δ) ^ b := pow_le_pow_right₀ hP1 h
  have hq : (1 + δ) ^ (2 * (Fintype.card ι * L) + 2 * L) < 41 / 40 := by
    rwa [← mul_add]
  intro m hm
  have hlen := fun (Γ : List (ι × Bool)) (hΓ : Γ ∈ contourFamily m) ↦
    length_le_of_mem_contourFamily_blockOffsets hm hΓ
  have hdiam (y : ι → ZMod (L * N)) : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) U y Γ * (pathHolonomy (Pi.single · 1) U y Γ')⁻¹ :
        Aˣ) : A) - 1‖ ≤ (1 + δ) ^ (2 * (Fintype.card ι * L)) - 1 := by
    intro Γ hΓ Γ' hΓ'
    refine (norm_coe_pathHolonomy_units_mul_inv_sub_one_le _ U hU y Γ Γ').trans ?_
    have := hmono (show Γ.length + Γ'.length ≤ 2 * (Fintype.card ι * L) by
      have := hlen Γ hΓ
      have := hlen Γ' hΓ'
      omega)
    linarith
  have hd40 : (1 + δ) ^ (2 * (Fintype.card ι * L)) - 1 < 1 / 40 := by
    have := hmono (show 2 * (Fintype.card ι * L) ≤ 2 * (Fintype.card ι * L) + 2 * L by omega)
    linarith
  refine ⟨fun Γ hΓ Γ' hΓ' ↦ (hdiam _ Γ hΓ Γ' hΓ').trans_lt hd40,
    fun Γ hΓ Γ' hΓ' ↦ (hdiam _ Γ hΓ Γ' hΓ').trans_lt hd40, ?_⟩
  exact norm_complexBlockLoop_sub_one_lt (Pi.single · 1) L hU hlen hq.le _ c.dir

/-- **The exponential fields in `𝒪'_c`** (YM3 prop:flat-complex-averaging (i), one step, for
`𝐔 = e^{iηA'}`): if `‖Z(l)‖ ≤ r` on every link and `2 (dL + L) r < log (41/40)`, then
`exp (i Z) ∈ 𝒪'_c` for every coarse link `c`. -/
theorem expField_mem_complexBlockAverageDomain {Z : LatticeLink (ι → ZMod (L * N)) ι → A}
    {r : ℝ} (hZ : ∀ l, ‖Z l‖ ≤ r)
    (hr : 2 * (Fintype.card ι * L + L) * r < Real.log (41 / 40))
    (c : LatticeLink (ι → ZMod N) ι) : expField Z ∈ complexBlockAverageDomain A L N c := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hU (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ‖(expField Z l : A) - 1‖ ≤ Real.exp r - 1 ∧
        ‖(↑(expField Z l)⁻¹ : A) - 1‖ ≤ Real.exp r - 1 := by
    have hn : ‖Complex.I • Z l‖ ≤ r := by rw [norm_smul, Complex.norm_I, one_mul]; exact hZ l
    rw [coe_expField, coe_expField_inv]
    refine ⟨(norm_exp_sub_one_le _).trans ?_, (norm_exp_sub_one_le _).trans ?_⟩
    · linarith [Real.exp_le_exp.2 hn]
    · rw [norm_neg]
      linarith [Real.exp_le_exp.2 hn]
  refine mem_complexBlockAverageDomain_of_norm_sub_one_le hU ?_ c
  rw [add_sub_cancel, ← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 41 / 40),
    Real.exp_lt_exp]
  push_cast
  linarith

/-- **The complex block average stays near `1`** (YM3 I-3-53): if the links and their inverses
are within `δ` of `1`, `(1 + δ)^{2(dL + L)} ≤ 41/40`, and `t < 1` bounds the loop bound of
`norm_complexBlockLoop_sub_one_le` at `K = dL`, the average and its inverse are within
`e^{t/(1-t)} (1 + δ)^L - 1` of `1`: every loop is within `t`, its logarithm within
`t / (1 - t)` (I-3-15), and the average of the `L^d` logarithms as well. -/
theorem norm_coe_complexBlockAverage_sub_one_le
    {U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ} {δ t : ℝ}
    (hU : ∀ l, ‖(U l : A) - 1‖ ≤ δ ∧ ‖(↑(U l)⁻¹ : A) - 1‖ ≤ δ)
    (hq : (1 + δ) ^ (2 * (Fintype.card ι * L + L)) ≤ 41 / 40)
    (ht : (1 + 4 * ((1 + δ) ^ (2 * (Fintype.card ι * L)) - 1)) /
      (1 - 4 * ((1 + δ) ^ (2 * (Fintype.card ι * L)) - 1)) *
        (1 + δ) ^ (2 * (Fintype.card ι * L + L)) - 1 ≤ t) (ht1 : t < 1)
    (c : LatticeLink (ι → ZMod N) ι) :
    ‖(complexBlockAverage L N U c : A) - 1‖ ≤ Real.exp (t / (1 - t)) * (1 + δ) ^ L - 1 ∧
      ‖(↑(complexBlockAverage L N U c)⁻¹ : A) - 1‖ ≤
        Real.exp (t / (1 - t)) * (1 + δ) ^ L - 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hq' : (1 + δ) ^ (2 * (Fintype.card ι * L) + 2 * L) ≤ 41 / 40 := by rwa [← mul_add]
  have ht' : (1 + 4 * ((1 + δ) ^ (2 * (Fintype.card ι * L)) - 1)) /
      (1 - 4 * ((1 + δ) ^ (2 * (Fintype.card ι * L)) - 1)) *
        (1 + δ) ^ (2 * (Fintype.card ι * L) + 2 * L) - 1 ≤ t := by
    rwa [← mul_add]
  set y := torusBlockCenter L N c.site
  have hlog (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      ‖seriesLog ℂ (complexBlockLoop (Pi.single · 1) L U y c.dir m)‖ ≤ t / (1 - t) := by
    have hW := (norm_complexBlockLoop_sub_one_le (Pi.single · 1) L hU
      (fun Γ hΓ ↦ length_le_of_mem_contourFamily_blockOffsets hm hΓ) hq' y c.dir).trans ht'
    refine (norm_seriesLog_le (𝕂 := ℂ) (hW.trans_lt ht1)).trans ?_
    have hx := norm_nonneg (complexBlockLoop (Pi.single · 1) L U y c.dir m - 1)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have ht0 : 0 ≤ t / (1 - t) := by
    have hP1 : 1 ≤ 1 + δ := by linarith [(norm_nonneg _).trans (hU ⟨0, c.dir⟩).1]
    have h1 : 1 ≤ (1 + δ) ^ (2 * (Fintype.card ι * L)) := one_le_pow₀ hP1
    have h2 : 1 ≤ (1 + δ) ^ (2 * (Fintype.card ι * L) + 2 * L) := one_le_pow₀ hP1
    have h3 := pow_le_pow_right₀ hP1
      (show 2 * (Fintype.card ι * L) ≤ 2 * (Fintype.card ι * L) + 2 * L by omega)
    have hfrac : 1 ≤ (1 + 4 * ((1 + δ) ^ (2 * (Fintype.card ι * L)) - 1)) /
        (1 - 4 * ((1 + δ) ^ (2 * (Fintype.card ι * L)) - 1)) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have := one_le_mul_of_one_le_of_one_le hfrac h2
    exact div_nonneg (by linarith) (by linarith)
  set Z : A := (((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
    seriesLog ℂ (complexBlockLoop (Pi.single · 1) L U y c.dir m)) with hZ
  have hZn : ‖Z‖ ≤ t / (1 - t) := norm_inv_pow_smul_sum_blockOffsets_le ht0 hlog
  set S := pathHolonomy (Pi.single · 1) U y (List.replicate L (c.dir, true))
  have hS := norm_coe_pathHolonomy_units_sub_one_le (Pi.single · 1) U hU y
    (List.replicate L (c.dir, true))
  rw [List.length_replicate] at hS
  have hE : ‖exp Z - 1‖ ≤ Real.exp (t / (1 - t)) - 1 :=
    (norm_exp_sub_one_le Z).trans (by linarith [Real.exp_le_exp.2 hZn])
  have hE' : ‖exp (-Z) - 1‖ ≤ Real.exp (t / (1 - t)) - 1 :=
    (norm_exp_sub_one_le (-Z)).trans (by rw [norm_neg]; linarith [Real.exp_le_exp.2 hZn])
  have hval : (complexBlockAverage L N U c : A) = exp Z * (S : A) := by
    simp only [complexBlockAverage, Units.val_mul, coe_expUnit, hZ, S, y]
  have hinv : (↑(complexBlockAverage L N U c)⁻¹ : A) = (↑S⁻¹ : A) * exp (-Z) := by
    simp only [complexBlockAverage, mul_inv_rev, Units.val_mul, coe_expUnit_inv, hZ, S, y]
  constructor
  · rw [hval]
    exact (norm_mul_sub_one_le_mul_one_add hE hS.1).trans (le_of_eq (by ring))
  · rw [hinv]
    exact (norm_mul_sub_one_le_mul_one_add hS.2 hE').trans (le_of_eq (by ring))

end Torus

end LatticeGauge
