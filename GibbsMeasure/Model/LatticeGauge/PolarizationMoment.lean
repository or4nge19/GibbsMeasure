/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.InductiveClass
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.CurvatureSymbol

/-!
# The moments of a polarisation kernel and the typed coupling coefficient

A **polarisation kernel** is a family `Π_{μν}(x)`, `x ∈ ℤ^ι`, the second variation of a
gauge-invariant functional in the bonds `(x, μ)` and `(0, ν)` (T. Bałaban, CMP 109 (1987), (5.1),
(5.5)). Its moments are `m₀ = ∑_x Π_{μν}(x)`, `m₁ = ∑_x Π_{μν}(x) x_κ` and the second-moment
tensor `M_{μνκλ} = ∑_x Π_{μν}(x) x_κ x_λ` (`moment2`), whose entry at `(μ, ν, μ, ν)` is the
coefficient `∑_x Π_{μν}(x) x_μ x_ν` of CMP 109 (1.22), (5.42) (`moment2_apply_self`).

**The linear relations** (CMP 109 (5.30)–(5.42), in the coefficient form). Under absolute
summability of `|Π(x)| (1 + |x|₁)³`:

* the lattice Ward identity (5.9), `∑_μ (Π_{μν}(x − e_μ) − Π_{μν}(x)) = 0`, summed against a
  polynomial, gives `∑_μ ∑_x Π_{μν}(x) (P(x + e_μ) − P(x)) = 0` (`sum_tsum_mul_sub_eq_zero`);
  at degree one, `m₀ = 0` (`moment0_eq_zero`);
* the reflection of all the directions, `Π_{μν}(−x − e_μ + e_ν) = Π_{μν}(x)` (CMP 109 (5.7) at
  `ε = −1`), gives `m₁ = 0` (`moment1_eq_zero`);
* the bond exchange (5.8), `Π_{μν}(−x) = Π_{νμ}(x)`, makes `M` symmetric in `(μ, ν)`, and the
  Ward identity at degree three gives the cyclic relation: `M` is a **transversal symmetric
  symbol** (`isTransversalSymbol_moment2`).

Hence (`SignedPerm.quadSymbol_symbolCurvature`) `M` is the symbol of a curvature form, and:

* **the typed coupling coefficient** (`exists_eq_smul_moment2_tracelessDiagonal`,
  `exists_eq_smul_moment2_offDiagonalSymm`): for a family of polarisation kernels linear in
  `h₀ ∈ 𝖵_r` (`r = 3, 6`) whose second moments are equivariant under the signed permutations,
  `M(h₀) = −β^r · quadSymbol (h₀ ⊙ δ)` for one number `β^r`; the counterterm
  `β^r 𝖠^r` with `M(𝖠^r(h₀)) = −quadSymbol (h₀ ⊙ δ)` removes the whole second-order part
  (`moment2_sub_smul_eq_zero_of_eq_smul`);
* **the scalar coefficient** (`exists_eq_smul_moment2_one`): an invariant kernel has
  `M = −β · quadSymbol (δ ⊙ δ)`, and `β = ∑_x Π_{μν}(x) x_μ x_ν` for every `μ ≠ ν`,
  CMP 109 (5.36), (5.42).

* **re-filing** (`moment2_finsetSum_eq_smul`): the typed coefficient of a finite sum of
  families is the sum of their coefficients ([CA] Lemma 10.4:lem-typed-refiling, the coefficient
  of the remnant family included in `μ`).

This is [CA] Lemma 10.4:lem-typed-slot-kernel, step `(∗)`, links (B8)–(B9): the linear relations
between the Taylor coefficients of order two hold with the typed coefficient `β^r 𝖳^r(h₀)` in
place of the scalar one. What is not here is analytic: the third-order remainder of the
polarisation tensor and its decay (CMP 109 (5.37)–(5.38), (5.44)), which are those of each kernel
of the family separately.
-/

@[expose] public section

noncomputable section

open Finset SignedPerm

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Moments -/

/-- The weight `1 + |x|₁` of a site of `ℤ^ι`. -/
def latticeWeight (x : ι → ℤ) : ℝ := 1 + ∑ i, |(x i : ℝ)|

omit [DecidableEq ι] in
theorem one_le_latticeWeight (x : ι → ℤ) : 1 ≤ latticeWeight x :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)

omit [DecidableEq ι] in
theorem abs_le_latticeWeight (x : ι → ℤ) (i : ι) : |(x i : ℝ)| ≤ latticeWeight x :=
  (single_le_sum (fun j _ ↦ abs_nonneg ((x j : ℤ) : ℝ)) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

/-- The zeroth moment `∑_x Π_{μν}(x)`. -/
def moment0 (K : ι → ι → (ι → ℤ) → ℝ) (μ ν : ι) : ℝ := ∑' x, K μ ν x

/-- The first moment `∑_x Π_{μν}(x) x_κ`. -/
def moment1 (K : ι → ι → (ι → ℤ) → ℝ) (μ ν κ : ι) : ℝ := ∑' x, K μ ν x * x κ

/-- **The second-moment tensor** `M_{μνκλ} = ∑_x Π_{μν}(x) x_κ x_λ` of a polarisation kernel. -/
def moment2 (K : ι → ι → (ι → ℤ) → ℝ) : ι → ι → ι → ι → ℝ :=
  fun μ ν κ l ↦ ∑' x, K μ ν x * x κ * x l

omit [Fintype ι] [DecidableEq ι] in
/-- The diagonal entries of the second-moment tensor are the β-coefficients of CMP 109 (1.22). -/
theorem moment2_apply_self (K : ι → ι → (ι → ℤ) → ℝ) (μ ν : ι) :
    moment2 K μ ν μ ν = betaCoefficient (K μ ν) μ ν :=
  rfl

/-- **Summable moments.** A kernel with `∑_x |Π(x)| (1 + |x|₁)³ < ∞`. -/
def HasMoments3 (K : ι → ι → (ι → ℤ) → ℝ) : Prop :=
  ∀ μ ν, Summable fun x ↦ |K μ ν x| * latticeWeight x ^ 3

omit [DecidableEq ι] in
theorem HasMoments3.summable_mul {K : ι → ι → (ι → ℤ) → ℝ} (hK : HasMoments3 K) {P : (ι → ℤ) → ℝ}
    {C : ℝ} (hP : ∀ x, |P x| ≤ C * latticeWeight x ^ 3) (μ ν : ι) :
    Summable fun x ↦ K μ ν x * P x :=
  ((hK μ ν).mul_left C).of_norm_bounded fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    calc |K μ ν x| * |P x| ≤ |K μ ν x| * (C * latticeWeight x ^ 3) :=
          mul_le_mul_of_nonneg_left (hP x) (abs_nonneg _)
      _ = C * (|K μ ν x| * latticeWeight x ^ 3) := by ring

omit [DecidableEq ι] in
/-- A monomial of degree at most three in the shifted coordinates is bounded by the weight. -/
theorem abs_shift_le_latticeWeight (x : ι → ℤ) (e : ι → ℤ) (he : ∀ i, |(e i : ℝ)| ≤ 1) (i : ι) :
    |((x + e) i : ℝ)| ≤ latticeWeight x := by
  have h1 := abs_le_latticeWeight x i
  have h2 : |((x + e) i : ℝ)| ≤ |(x i : ℝ)| + 1 := by
    have e1 : (((x + e) i : ℤ) : ℝ) = (x i : ℝ) + (e i : ℝ) := by
      rw [Pi.add_apply, Int.cast_add]
    rw [e1]
    exact (abs_add_le _ _).trans (by linarith [he i])
  calc _ ≤ |(x i : ℝ)| + 1 := h2
    _ ≤ latticeWeight x := by
      unfold latticeWeight
      linarith [single_le_sum (fun j _ ↦ abs_nonneg ((x j : ℤ) : ℝ)) (mem_univ i)]

omit [Fintype ι] in
theorem abs_single_le_one (μ i : ι) : |((Pi.single μ (1 : ℤ) : ι → ℤ) i : ℝ)| ≤ 1 := by
  by_cases h : i = μ
  · subst h; simp
  · simp [h]

/-! ### The Ward identity against polynomials -/

/-- **The lattice Ward identity summed against a polynomial**: if
`∑_μ (Π_{μν}(x − e_μ) − Π_{μν}(x)) = 0`, then `∑_μ ∑_x Π_{μν}(x) (P(x + e_μ) − P(x)) = 0`. -/
theorem sum_tsum_mul_sub_eq_zero {K : ι → ι → (ι → ℤ) → ℝ}
    (hW : ∀ ν x, ∑ μ, (K μ ν (x - Pi.single μ 1) - K μ ν x) = 0) {P : (ι → ℤ) → ℝ}
    (hP : ∀ μ ν, Summable fun x ↦ K μ ν x * P x)
    (hP' : ∀ μ ν, Summable fun x ↦ K μ ν x * P (x + Pi.single μ 1)) (ν : ι) :
    ∑ μ, ∑' x, K μ ν x * (P (x + Pi.single μ 1) - P x) = 0 := by
  have hshift : ∀ μ, ∑' x, K μ ν (x - Pi.single μ 1) * P x =
      ∑' x, K μ ν x * P (x + Pi.single μ 1) := fun μ ↦ by
    rw [← (Equiv.addRight (Pi.single μ (1 : ℤ))).tsum_eq]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have hs : ∀ μ, Summable fun x ↦ K μ ν (x - Pi.single μ 1) * P x := fun μ ↦ by
    rw [← (Equiv.addRight (Pi.single μ (1 : ℤ))).summable_iff]
    simpa [Function.comp_def] using hP' μ ν
  have h0 : ∑' x, ∑ μ, (K μ ν (x - Pi.single μ 1) * P x - K μ ν x * P x) = 0 := by
    simp only [← sub_mul, ← sum_mul, hW, zero_mul, tsum_zero]
  rw [Summable.tsum_finsetSum fun μ _ ↦ (hs μ).sub (hP μ ν)] at h0
  rw [← h0]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [Summable.tsum_sub (hs μ) (hP μ ν), hshift, ← Summable.tsum_sub (hP' μ ν) (hP μ ν)]
  exact tsum_congr fun x ↦ by ring

/-! ### The zeroth and first moments vanish -/

variable {K : ι → ι → (ι → ℤ) → ℝ}

/-- **Gauge invariance kills the zeroth moment**: `∑_x Π_{κν}(x) = 0`. -/
theorem moment0_eq_zero (hK : HasMoments3 K)
    (hW : ∀ ν x, ∑ μ, (K μ ν (x - Pi.single μ 1) - K μ ν x) = 0) (κ ν : ι) :
    moment0 K κ ν = 0 := by
  have hP : ∀ μ ν, Summable fun x ↦ K μ ν x * (x κ : ℝ) := fun μ ν ↦
    hK.summable_mul (C := 1) (fun x ↦ by
      rw [one_mul]
      exact (abs_le_latticeWeight x κ).trans
        (le_self_pow₀ (one_le_latticeWeight x) (by norm_num))) μ ν
  have hP' : ∀ μ ν, Summable fun x ↦ K μ ν x * (((x + Pi.single μ 1 : ι → ℤ) κ : ℤ) : ℝ) :=
    fun μ ν ↦
    hK.summable_mul (C := 1) (fun x ↦ by
      rw [one_mul]
      exact (abs_shift_le_latticeWeight x _ (abs_single_le_one μ) κ).trans
        (le_self_pow₀ (one_le_latticeWeight x) (by norm_num))) μ ν
  have h := sum_tsum_mul_sub_eq_zero hW (P := fun x ↦ (x κ : ℝ)) hP hP' ν
  have e : ∀ μ, ∑' x, K μ ν x * ((((x + Pi.single μ 1 : ι → ℤ) κ : ℤ) : ℝ) - (x κ : ℝ)) =
      if κ = μ then moment0 K μ ν else 0 := fun μ ↦ by
    by_cases hμ : κ = μ
    · subst hμ
      simp [moment0]
    · simp [hμ]
  simp only [e, sum_ite_eq, mem_univ, ↓reduceIte] at h
  exact h

/-- **The reflection of all the directions kills the first moment**: if
`Π_{μν}(−x − e_μ + e_ν) = Π_{μν}(x)` and `m₀ = 0`, then `∑_x Π_{μν}(x) x_κ = 0`. -/
theorem moment1_eq_zero (hK : HasMoments3 K)
    (hW : ∀ ν x, ∑ μ, (K μ ν (x - Pi.single μ 1) - K μ ν x) = 0)
    (hE : ∀ μ ν x, K μ ν (-x - Pi.single μ 1 + Pi.single ν 1) = K μ ν x) (μ ν κ : ι) :
    moment1 K μ ν κ = 0 := by
  have hm0 := moment0_eq_zero hK hW μ ν
  set c : ι → ℤ := -Pi.single μ 1 + Pi.single ν 1
  let e : (ι → ℤ) ≃ (ι → ℤ) := (Equiv.neg _).trans (Equiv.addRight c)
  have he : ∀ x, e x = -x - Pi.single μ 1 + Pi.single ν 1 := fun x ↦ by
    simp only [e, c, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    abel
  have h1 : Summable fun x ↦ K μ ν x * (x κ : ℝ) :=
    hK.summable_mul (C := 1) (fun x ↦ by
      rw [one_mul]
      exact (abs_le_latticeWeight x κ).trans
        (le_self_pow₀ (one_le_latticeWeight x) (by norm_num))) μ ν
  have h0 : Summable fun x ↦ K μ ν x :=
    (hK μ ν).of_norm_bounded fun x ↦ by
      rw [Real.norm_eq_abs]
      exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (one_le_latticeWeight x))
  have hpt : ∀ x, K μ ν (e x) * ((e x κ : ℤ) : ℝ) =
      -(K μ ν x * (x κ : ℝ)) + (c κ : ℝ) * K μ ν x := fun x ↦ by
    rw [he, hE]
    simp only [c, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    push_cast
    ring
  have key : ∑' x, K μ ν x * (x κ : ℝ) =
      -(∑' x, K μ ν x * (x κ : ℝ)) + (c κ : ℝ) * ∑' x, K μ ν x := by
    conv_lhs => rw [← e.tsum_eq]
    simp only [hpt]
    rw [Summable.tsum_add h1.neg (h0.mul_left _), tsum_neg, tsum_mul_left]
  have hm0' : ∑' x, K μ ν x = 0 := hm0
  rw [hm0', mul_zero, add_zero] at key
  change ∑' x, K μ ν x * (x κ : ℝ) = 0
  linarith

/-! ### The second moment is a transversal symmetric symbol -/

omit [Fintype ι] [DecidableEq ι] in
/-- **The bond exchange makes the second moment symmetric**: if `Π_{μν}(−x) = Π_{νμ}(x)`, then
`M_{μνκλ} = M_{νμκλ}`. -/
theorem moment2_comm (hS : ∀ μ ν x, K μ ν (-x) = K ν μ x) (μ ν κ l : ι) :
    moment2 K ν μ κ l = moment2 K μ ν κ l := by
  simp only [moment2]
  rw [← (Equiv.neg (ι → ℤ)).tsum_eq]
  refine tsum_congr fun x ↦ ?_
  simp only [Equiv.neg_apply, hS, Pi.neg_apply, Int.cast_neg]
  ring

/-- **The Ward identity at degree three**: with `m₀ = m₁ = 0`,
`M_{κνλρ} + M_{λνκρ} + M_{ρνκλ} = 0`. -/
theorem moment2_cyclic (hK : HasMoments3 K)
    (hW : ∀ ν x, ∑ μ, (K μ ν (x - Pi.single μ 1) - K μ ν x) = 0)
    (hE : ∀ μ ν x, K μ ν (-x - Pi.single μ 1 + Pi.single ν 1) = K μ ν x) (κ ν l ρ : ι) :
    moment2 K κ ν l ρ + moment2 K l ν κ ρ + moment2 K ρ ν κ l = 0 := by
  -- the cubic monomial and its shifts
  set P : (ι → ℤ) → ℝ := fun x ↦ (x κ : ℝ) * (x l : ℝ) * (x ρ : ℝ)
  have hw3 : ∀ x (e : ι → ℤ), (∀ i, |(e i : ℝ)| ≤ 1) →
      |P (x + e)| ≤ 1 * latticeWeight x ^ 3 := fun x e he ↦ by
    have hw := abs_shift_le_latticeWeight x e he
    have hW0 : 0 ≤ latticeWeight x := zero_le_one.trans (one_le_latticeWeight x)
    simp only [P, one_mul, abs_mul]
    calc |((x + e) κ : ℝ)| * |((x + e) l : ℝ)| * |((x + e) ρ : ℝ)| ≤
        latticeWeight x * latticeWeight x * latticeWeight x :=
          mul_le_mul (mul_le_mul (hw κ) (hw l) (abs_nonneg _) hW0) (hw ρ) (abs_nonneg _)
            (mul_nonneg hW0 hW0)
      _ = latticeWeight x ^ 3 := by ring
  have hP : ∀ μ ν, Summable fun x ↦ K μ ν x * P x := fun μ ν ↦
    hK.summable_mul (C := 1) (fun x ↦ by simpa using hw3 x 0 (fun _ ↦ by simp)) μ ν
  have hP' : ∀ μ ν, Summable fun x ↦ K μ ν x * P (x + Pi.single μ 1) := fun μ ν ↦
    hK.summable_mul (fun x ↦ hw3 x _ (abs_single_le_one μ)) μ ν
  have h := sum_tsum_mul_sub_eq_zero hW hP hP' ν
  -- the summable pieces
  have hmono : ∀ μ (f : (ι → ℤ) → ℝ), (∀ x, |f x| ≤ 1 * latticeWeight x ^ 3) →
      Summable fun x ↦ K μ ν x * f x := fun μ f hf ↦ hK.summable_mul hf μ ν
  have hle1 : ∀ x : ι → ℤ, latticeWeight x ≤ latticeWeight x ^ 3 := fun x ↦
    le_self_pow₀ (one_le_latticeWeight x) (by norm_num)
  have hle2 : ∀ x : ι → ℤ, latticeWeight x ^ 2 ≤ latticeWeight x ^ 3 := fun x ↦
    pow_le_pow_right₀ (one_le_latticeWeight x) (by norm_num)
  have hm0 := moment0_eq_zero hK hW
  have hm1 := moment1_eq_zero hK hW hE
  have hsplit : ∀ μ, ∑' x, K μ ν x * (P (x + Pi.single μ 1) - P x) =
      (if κ = μ then 1 else 0) * moment2 K μ ν l ρ +
        (if l = μ then 1 else 0) * moment2 K μ ν κ ρ +
        (if ρ = μ then 1 else 0) * moment2 K μ ν κ l := by
    intro μ
    set da : ℝ := if κ = μ then 1 else 0
    set db : ℝ := if l = μ then 1 else 0
    set dc : ℝ := if ρ = μ then 1 else 0
    have hpt : ∀ x, K μ ν x * (P (x + Pi.single μ 1) - P x) =
        da * (K μ ν x * x l * x ρ) + db * (K μ ν x * x κ * x ρ) + dc * (K μ ν x * x κ * x l) +
          (da * db) * (K μ ν x * x ρ) + (da * dc) * (K μ ν x * x l) +
          (db * dc) * (K μ ν x * x κ) + (da * db * dc) * K μ ν x := fun x ↦ by
      simp only [P, Pi.add_apply, Int.cast_add, da, db, dc, Pi.single_apply]
      split_ifs <;> push_cast <;> ring
    have s2 : ∀ a b : ι, Summable fun x ↦ K μ ν x * x a * x b := fun a b ↦ by
      simpa only [mul_assoc] using hmono μ (fun x ↦ (x a : ℝ) * x b) fun x ↦ by
        rw [abs_mul, one_mul]
        exact (mul_le_mul (abs_le_latticeWeight x a) (abs_le_latticeWeight x b) (abs_nonneg _)
          (by linarith [one_le_latticeWeight x])).trans (by rw [← sq]; exact hle2 x)
    have s1 : ∀ a : ι, Summable fun x ↦ K μ ν x * x a := fun a ↦
      hmono μ (fun x ↦ (x a : ℝ)) fun x ↦ by
        rw [one_mul]; exact (abs_le_latticeWeight x a).trans (hle1 x)
    have s0 : Summable fun x ↦ K μ ν x := by
      simpa using hmono μ (fun _ ↦ 1) fun x ↦ by
        simpa using one_le_pow₀ (one_le_latticeWeight x)
    have H := ((((((((s2 l ρ).hasSum.mul_left da).add ((s2 κ ρ).hasSum.mul_left db)).add
      ((s2 κ l).hasSum.mul_left dc)).add ((s1 ρ).hasSum.mul_left (da * db))).add
      ((s1 l).hasSum.mul_left (da * dc))).add ((s1 κ).hasSum.mul_left (db * dc))).add
      (s0.hasSum.mul_left (da * db * dc)))
    rw [show (fun x ↦ K μ ν x * (P (x + Pi.single μ 1) - P x)) = _ from funext hpt,
      H.tsum_eq]
    have e1 : ∀ a, ∑' x, K μ ν x * (x a : ℝ) = 0 := fun a ↦ hm1 μ ν a
    have e0 : ∑' x, K μ ν x = 0 := hm0 μ ν
    rw [e1, e1, e1, e0]
    simp only [mul_zero, add_zero]
    rfl
  simp only [hsplit, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
    ↓reduceIte] at h
  exact h

/-- **The second moment of a polarisation kernel is a transversal symmetric symbol** (CMP 109
(5.30)–(5.35) in coefficient form). -/
theorem isTransversalSymbol_moment2 (hK : HasMoments3 K)
    (hW : ∀ ν x, ∑ μ, (K μ ν (x - Pi.single μ 1) - K μ ν x) = 0)
    (hE : ∀ μ ν x, K μ ν (-x - Pi.single μ 1 + Pi.single ν 1) = K μ ν x)
    (hS : ∀ μ ν x, K μ ν (-x) = K ν μ x) :
    IsTransversalSymbol (moment2 K) := by
  refine ⟨moment2_comm hS, fun μ ν κ l ↦ ?_, fun μ ν κ l ↦ ?_⟩
  · simp only [moment2]
    exact tsum_congr fun x ↦ by ring
  · have h := moment2_cyclic hK hW hE μ ν κ l
    have e : moment2 K κ ν μ l = moment2 K κ ν l μ := by
      simp only [moment2]
      exact tsum_congr fun x ↦ by ring
    rw [e] at h
    exact h

/-! ### The typed coupling coefficient -/

omit [DecidableEq ι] in
theorem moment2_add {K K' : ι → ι → (ι → ℤ) → ℝ} (hK : HasMoments3 K)
    (hK' : HasMoments3 K') : moment2 (K + K') = moment2 K + moment2 K' := by
  have hs : ∀ (K : ι → ι → (ι → ℤ) → ℝ), HasMoments3 K → ∀ μ ν κ l,
      Summable fun x ↦ K μ ν x * x κ * x l := fun K hK μ ν κ l ↦ by
    simpa only [mul_assoc] using hK.summable_mul (C := 1) (P := fun x ↦ (x κ : ℝ) * x l)
      (fun x ↦ by
        rw [abs_mul, one_mul]
        have hW0 : 0 ≤ latticeWeight x := zero_le_one.trans (one_le_latticeWeight x)
        calc |(x κ : ℝ)| * |(x l : ℝ)| ≤ latticeWeight x * latticeWeight x :=
              mul_le_mul (abs_le_latticeWeight x κ) (abs_le_latticeWeight x l) (abs_nonneg _)
                hW0
          _ ≤ latticeWeight x ^ 3 := by
              rw [← sq]; exact pow_le_pow_right₀ (one_le_latticeWeight x) (by norm_num)) μ ν
  funext μ ν κ l
  simp only [moment2, Pi.add_apply, add_mul]
  exact Summable.tsum_add (hs K hK μ ν κ l) (hs K' hK' μ ν κ l)

omit [Fintype ι] [DecidableEq ι] in
theorem moment2_smul (c : ℝ) (K : ι → ι → (ι → ℤ) → ℝ) :
    moment2 (c • K) = c • moment2 K := by
  funext μ ν κ l
  simp only [moment2, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

omit [DecidableEq ι] in
theorem HasMoments3.add {K K' : ι → ι → (ι → ℤ) → ℝ} (hK : HasMoments3 K)
    (hK' : HasMoments3 K') : HasMoments3 (K + K') := fun μ ν ↦
  ((hK μ ν).add (hK' μ ν)).of_nonneg_of_le
    (fun x ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_latticeWeight x)) 3))
    fun x ↦ by
      simp only [Pi.add_apply]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _)
        (pow_nonneg (zero_le_one.trans (one_le_latticeWeight x)) 3)

omit [DecidableEq ι] in
theorem HasMoments3.smul {K : ι → ι → (ι → ℤ) → ℝ} (hK : HasMoments3 K) (c : ℝ) :
    HasMoments3 (c • K) := fun μ ν ↦ by
  simpa [abs_mul, mul_assoc] using (hK μ ν).mul_left |c|

/-- The second moments of a linear family of kernels with summable moments on a subspace, as a
linear map on that subspace. -/
def moment2ₗ (V : Submodule ℝ (Matrix ι ι ℝ))
    (K : Matrix ι ι ℝ →ₗ[ℝ] ι → ι → (ι → ℤ) → ℝ) (hK : ∀ A ∈ V, HasMoments3 (K A)) :
    V →ₗ[ℝ] ι → ι → ι → ι → ℝ where
  toFun A := moment2 (K A)
  map_add' A B := by
    simp only [Submodule.coe_add, map_add]
    exact moment2_add (hK A A.2) (hK B B.2)
  map_smul' c A := by
    simp only [Submodule.coe_smul, map_smul, RingHom.id_apply]
    exact moment2_smul c _

/-- **The typed coupling coefficient on `𝖵₃`** (CMP 109 (5.30)–(5.42) with the typed
coefficient): a family of polarisation kernels, linear in `h₀ ∈ 𝖵₃`, each gauge invariant,
even under the reflection of all directions and symmetric under the bond exchange, with second
moments equivariant under the signed permutations, has `M(h₀) = −β · quadSymbol (h₀ ⊙ δ)` for one
number `β`. -/
theorem exists_eq_smul_moment2_tracelessDiagonal
    (K : Matrix ι ι ℝ →ₗ[ℝ] ι → ι → (ι → ℤ) → ℝ)
    (hK : ∀ A ∈ tracelessDiagonalSubmodule ℝ, HasMoments3 (K A))
    (hW : ∀ A ∈ tracelessDiagonalSubmodule ℝ, ∀ ν x,
      ∑ μ, (K A μ ν (x - Pi.single μ 1) - K A μ ν x) = 0)
    (hE : ∀ A ∈ tracelessDiagonalSubmodule ℝ, ∀ μ ν x,
      K A μ ν (-x - Pi.single μ 1 + Pi.single ν 1) = K A μ ν x)
    (hS : ∀ A ∈ tracelessDiagonalSubmodule ℝ, ∀ μ ν x, K A μ ν (-x) = K A ν μ x)
    (heq : ∀ r : SignedPerm ι, ∀ A ∈ tracelessDiagonalSubmodule ℝ,
      moment2 (K (congrAct r A)) = tensorAct4 r (moment2 (K A))) :
    ∃ β : ℝ, ∀ A ∈ tracelessDiagonalSubmodule ℝ,
      moment2 (K A) = -β • quadSymbol (kulkarniNomizu A) := by
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend (moment2ₗ _ K hK)
  have hΦA : ∀ A ∈ tracelessDiagonalSubmodule ℝ, Φ A = moment2 (K A) := fun A hA ↦
    LinearMap.congr_fun hΦ ⟨A, hA⟩
  obtain ⟨b, hb⟩ := exists_eq_smul_quadSymbol_kulkarniNomizu_tracelessDiagonal Φ
    (fun A hA ↦ by
      rw [hΦA A hA]
      exact isTransversalSymbol_moment2 (hK A hA) (hW A hA) (hE A hA) (hS A hA))
    fun r A hA ↦ by
      rw [hΦA _ (congrAct_mem_tracelessDiagonal r hA), hΦA A hA]
      exact heq r A hA
  exact ⟨-b, fun A hA ↦ by rw [← hΦA A hA, hb A hA, neg_neg]⟩

/-- **The typed coupling coefficient on `𝖵₆`**: as `exists_eq_smul_moment2_tracelessDiagonal`
for the off-diagonal symmetric matrices. -/
theorem exists_eq_smul_moment2_offDiagonalSymm
    (K : Matrix ι ι ℝ →ₗ[ℝ] ι → ι → (ι → ℤ) → ℝ)
    (hK : ∀ A ∈ offDiagonalSymmSubmodule ℝ, HasMoments3 (K A))
    (hW : ∀ A ∈ offDiagonalSymmSubmodule ℝ, ∀ ν x,
      ∑ μ, (K A μ ν (x - Pi.single μ 1) - K A μ ν x) = 0)
    (hE : ∀ A ∈ offDiagonalSymmSubmodule ℝ, ∀ μ ν x,
      K A μ ν (-x - Pi.single μ 1 + Pi.single ν 1) = K A μ ν x)
    (hS : ∀ A ∈ offDiagonalSymmSubmodule ℝ, ∀ μ ν x, K A μ ν (-x) = K A ν μ x)
    (heq : ∀ r : SignedPerm ι, ∀ A ∈ offDiagonalSymmSubmodule ℝ,
      moment2 (K (congrAct r A)) = tensorAct4 r (moment2 (K A))) :
    ∃ β : ℝ, ∀ A ∈ offDiagonalSymmSubmodule ℝ,
      moment2 (K A) = -β • quadSymbol (kulkarniNomizu A) := by
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend (moment2ₗ _ K hK)
  have hΦA : ∀ A ∈ offDiagonalSymmSubmodule ℝ, Φ A = moment2 (K A) := fun A hA ↦
    LinearMap.congr_fun hΦ ⟨A, hA⟩
  obtain ⟨b, hb⟩ := exists_eq_smul_quadSymbol_kulkarniNomizu_offDiagonalSymm Φ
    (fun A hA ↦ by
      rw [hΦA A hA]
      exact isTransversalSymbol_moment2 (hK A hA) (hW A hA) (hE A hA) (hS A hA))
    fun r A hA ↦ by
      rw [hΦA _ (congrAct_mem_offDiagonalSymm r hA), hΦA A hA]
      exact heq r A hA
  exact ⟨-b, fun A hA ↦ by rw [← hΦA A hA, hb A hA, neg_neg]⟩

omit [DecidableEq ι] in
/-- **The counterterm removes the whole second-order part** ([CA] Lemma 10.4:lem-typed-slot-kernel,
links (B8)–(B9)): if `M(F) = −β · S` and the counterterm has `M(𝖠) = −S`, then the renormalised
kernel `F − β 𝖠` has vanishing second moments. -/
theorem moment2_sub_smul_eq_zero_of_eq_smul {F Act : ι → ι → (ι → ℤ) → ℝ}
    (hF : HasMoments3 F) (hA : HasMoments3 Act) {β : ℝ} {S : ι → ι → ι → ι → ℝ}
    (hFβ : moment2 F = -β • S) (hAS : moment2 Act = -S) :
    moment2 (F - β • Act) = 0 := by
  have h := moment2_add hF (hA.smul (-β))
  rw [sub_eq_add_neg, ← neg_smul, h, moment2_smul, hFβ, hAS]
  funext μ ν κ l
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply]
  ring

/-- **The scalar coupling coefficient** (CMP 109 (5.36)): an invariant gauge-invariant kernel,
even and symmetric, has `M = −β · quadSymbol (δ ⊙ δ)`; and `β = ∑_x Π_{μν}(x) x_μ x_ν` for every
`μ ≠ ν` (CMP 109 (5.42)). -/
theorem exists_eq_smul_moment2_one (hK : HasMoments3 K)
    (hW : ∀ ν x, ∑ μ, (K μ ν (x - Pi.single μ 1) - K μ ν x) = 0)
    (hE : ∀ μ ν x, K μ ν (-x - Pi.single μ 1 + Pi.single ν 1) = K μ ν x)
    (hS : ∀ μ ν x, K μ ν (-x) = K ν μ x)
    (hinv : ∀ r : SignedPerm ι, tensorAct4 r (moment2 K) = moment2 K) :
    ∃ β : ℝ, moment2 K = -β • quadSymbol (kulkarniNomizu (1 : Matrix ι ι ℝ)) ∧
      ∀ μ ν, μ ≠ ν → betaCoefficient (K μ ν) μ ν = β := by
  obtain ⟨b, hb⟩ := exists_eq_smul_quadSymbol_kulkarniNomizu_one
    (isTransversalSymbol_moment2 hK hW hE hS) hinv
  refine ⟨-b, by rw [hb, neg_neg], fun μ ν hμν ↦ ?_⟩
  rw [← moment2_apply_self, hb, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, quadSymbol_kulkarniNomizu_one_apply hμν]
  ring

/-! ### Re-filing: the typed coefficient of a sum of families -/

omit [DecidableEq ι] in
theorem HasMoments3.zero : HasMoments3 (0 : ι → ι → (ι → ℤ) → ℝ) := fun μ ν ↦ by
  simp

omit [DecidableEq ι] in
theorem HasMoments3.finsetSum {α : Type*} (s : Finset α) {F : α → ι → ι → (ι → ℤ) → ℝ}
    (hF : ∀ i ∈ s, HasMoments3 (F i)) : HasMoments3 (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasMoments3.zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hF a (mem_insert_self a s)).add (ih fun i hi ↦ hF i (mem_insert_of_mem hi))

omit [DecidableEq ι] in
/-- The second moments of a finite sum of kernels with summable moments. -/
theorem moment2_finsetSum {α : Type*} (s : Finset α) {F : α → ι → ι → (ι → ℤ) → ℝ}
    (hF : ∀ i ∈ s, HasMoments3 (F i)) :
    moment2 (∑ i ∈ s, F i) = ∑ i ∈ s, moment2 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext μ ν κ l
    simp [moment2]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha,
      moment2_add (hF a (mem_insert_self a s))
        (HasMoments3.finsetSum s fun i hi ↦ hF i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (mem_insert_of_mem hi)]

omit [DecidableEq ι] in
/-- **The typed coefficient is additive under re-filing** ([CA] Lemma 10.4:lem-typed-refiling,
the bookkeeping of `μ`): if the pieces `F_i` of a family have second moments `−β_i S`, the
family `∑ F_i` has second moment `−(∑ β_i) S`; re-filing a remnant piece among the terms of a
later level moves its coefficient with it. -/
theorem moment2_finsetSum_eq_smul {α : Type*} (s : Finset α)
    {F : α → ι → ι → (ι → ℤ) → ℝ} (hF : ∀ i ∈ s, HasMoments3 (F i)) {β : α → ℝ}
    {S : ι → ι → ι → ι → ℝ} (hβ : ∀ i ∈ s, moment2 (F i) = -β i • S) :
    moment2 (∑ i ∈ s, F i) = -(∑ i ∈ s, β i) • S := by
  rw [moment2_finsetSum s hF, sum_congr rfl hβ, ← sum_smul, ← sum_neg_distrib]

end LatticeGauge
