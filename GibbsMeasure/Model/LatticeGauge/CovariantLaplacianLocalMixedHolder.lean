/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianLocalMixed

/-!
# The local Hölder bound for the covariant Laplace equation with a Hölder source

On the unit torus `(ℤ/n)^ι` let `D* D v = D* J + f` near a site, `D` the covariant difference
matrix of a unitary gauge field, with `J` and the links Hölder at the scale `m` of the patch. The
covariant difference `(D v)(·, μ)` is then Hölder at every exponent `α` below the exponent `β` of
the source: the Hölder form of the local mixed bound of `CovariantLaplacianLocalMixed`.

* `norm_covariantDiff_add_sum_sub_le_of_covariantLaplacian_eq_codiff_holder`: the flat
  difference of `(D v)(·, μ)` along a path of length `|l| ≤ m` is at most `(|l| / m)^α` times a
  constant in the local data, from the Hölder conjunct of
  `norm_latticeDerivCLM_apply_le_and_add_sum_sub_le_of_torusCutoff_holder`;
* `exists_norm_pathHolonomy_covariantDiff_sub_le_of_laplacian_eq_holder`: the
  transported difference along words of length at most `m`, from plaquettes alone, for the
  equation `D* D w = (D t)(·, ν) + f` with a Hölder site source `t`;
* `localMixedHolderBound_le_mul`, `norm_apply_sub_le_of_norm_sub_one_le`: their constant and the
  transport step.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40), (3.45), pp. 397–398.
-/

@[expose] public section

open Finset Matrix LatticeResolvent

namespace LatticeGauge.Multiscale

section Flat

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}
  [NeZero n]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The local Hölder bound for the covariant Laplace equation with a Hölder source** (the local
step of the Hölder bound of `∇_U G ∇_U*` on a Hölder source, T. Bałaban, CMP 99 (1985), 389,
(3.45), p. 398; not (3.45) itself): under the hypotheses of
`norm_covariantDiff_apply_le_of_covariantLaplacian_eq_codiff_holder`, for `0 ≤ α < β` and every
path `l` of unit steps of length at most `m` from `x`, `(D v)(x + Σ l, μ) - (D v)(x, μ)` is at most
`(|l| / m)^α` times the stated constant. Proof: the Hölder conjunct of
`norm_latticeDerivCLM_apply_le_and_add_sum_sub_le_of_torusCutoff_holder` for the flat difference,
and the Hölder bounds of `v` and of the links for the coefficient `U - 1`. -/
theorem norm_covariantDiff_add_sum_sub_le_of_covariantLaplacian_eq_codiff_holder [Nonempty ι]
    {m : ℕ} (hm : 0 < m) {α β U₁ F₁ M a b JH UH M' G₁ K : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β)
    (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : (ι → ZMod n) × κ → ℂ)
    (J : ((ι → ZMod n) × ι) × κ → ℂ) (f : (ι → ZMod n) → 𝔼) (x : ι → ZMod n)
    (hM' : M' = M + 2 * a * U₁)
    (hG₁ : G₁ = F₁ + Fintype.card ι * (a * M) + (b + Fintype.card ι * a ^ 2) * U₁)
    (hK : K = 32 / (1 - β) * Fintype.card ι * (M' + 2 * U₁) +
      6 * (U₁ + G₁ + 2 * Fintype.card ι * U₁ + Fintype.card ι * M'))
    (heq : ∀ y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ v) y =
      euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y)
    (hv : ∀ y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 →
      ‖euclideanField v y‖ ≤ U₁ * m)
    (hJ : ∀ y ν, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 →
      ‖euclideanField J (y, ν)‖ ≤ M)
    (hf : ∀ y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      ‖f y‖ ≤ F₁ / m)
    (hamp : ∀ y ν, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 →
      ‖(U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ a / m)
    (hdiv : ∀ y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      ‖divergence (Pi.single · 1) (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y‖ ≤ b / m ^ 2)
    (hJH : ∀ ν y (l : List (ι → ZMod n)),
      (∀ w ∈ l, ∃ ν, w = Pi.single ν 1 ∨ w = -Pi.single ν 1) →
      torusDist x y ≤ 4 * Fintype.card ι * m → torusDist x (y + l.sum) ≤ 4 * Fintype.card ι * m →
      ‖euclideanField J (y + l.sum, ν) - euclideanField J (y, ν)‖ ≤
        JH * ((l.length : ℝ) / m) ^ β)
    (hUH : ∀ ν y (l : List (ι → ZMod n)),
      (∀ w ∈ l, ∃ ν, w = Pi.single ν 1 ∨ w = -Pi.single ν 1) →
      torusDist x y ≤ 4 * Fintype.card ι * m → torusDist x (y + l.sum) ≤ 4 * Fintype.card ι * m →
      ‖(U ⟨y + l.sum, ν⟩ : 𝔼 →L[ℂ] 𝔼) - U ⟨y, ν⟩‖ ≤ UH / m * ((l.length : ℝ) / m) ^ β)
    (μ : ι) (l : List (ι → ZMod n))
    (hl : ∀ w ∈ l, ∃ ν, w = Pi.single ν 1 ∨ w = -Pi.single ν 1) (hlm : (l.length : ℝ) ≤ m) :
    ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
        (x + l.sum, μ) -
      euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v) (x, μ)‖ ≤
      ((l.length : ℝ) / m) ^ α * ((8 / β + 11 / (1 - β)) * Fintype.card ι *
          (M' + (JH + 2 * UH * U₁ + 2 * a * K) + 4 * U₁ + 2 * K) +
        32 / (1 - α) * (U₁ + G₁ + 2 * Fintype.card ι * U₁ + Fintype.card ι * M') +
        (UH * U₁ + a * K)) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hmc : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hcancel : ∀ c C : ℝ, c / m * (C * m) = c * C := fun c C ↦ by
    rw [mul_comm C (m : ℝ), ← mul_assoc, div_mul_cancel₀ c hm0.ne']
  have hop : ∀ (A : 𝔼 →L[ℂ] 𝔼) (w : 𝔼) (c C : ℝ), 0 ≤ c → ‖A‖ ≤ c / m → ‖w‖ ≤ C * m →
      ‖A w‖ ≤ c * C := fun A w c C hc hA hw ↦
    ((A.le_opNorm w).trans (mul_le_mul hA hw (norm_nonneg _) (div_nonneg hc hm0.le))).trans_eq
      (hcancel c C)
  have hopr : ∀ (A : 𝔼 →L[ℂ] 𝔼) (w : 𝔼) (c C r : ℝ), ‖A‖ ≤ c / m * r → ‖w‖ ≤ C * m →
      ‖A w‖ ≤ c * C * r := fun A w c C r hA hw ↦
    ((A.le_opNorm w).trans (mul_le_mul hA hw (norm_nonneg _)
      ((norm_nonneg _).trans hA))).trans_eq (by rw [mul_right_comm (c / m) r (C * m), hcancel])
  have hstar : ∀ A : 𝔼 →L[ℂ] 𝔼, ‖star A‖ = ‖A‖ := fun A ↦ _root_.norm_star A
  have hstep : ∀ (y : ι → ZMod n) (ν : ι), torusDist x (y + Pi.single ν 1) ≤ torusDist x y + 1 ∧
      torusDist x (y + -Pi.single ν 1) ≤ torusDist x y + 1 := fun y ν ↦ by
    refine ⟨(torusDist_triangle x y _).trans (add_le_add le_rfl (torusDist_add_single_le y ν)),
      (torusDist_triangle x y _).trans (add_le_add le_rfl ?_)⟩
    have h := torusDist_add_single_le (y + -Pi.single ν 1) ν
    rwa [neg_add_cancel_right, torusDist_comm] at h
  have hR0 : (0 : ℝ) ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m := by positivity
  have h4R :
      (4 * Fintype.card ι * m : ℝ) ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m := by
    nlinarith [mul_nonneg (sq_nonneg (8 * (Fintype.card ι : ℝ) - 1)) hm0.le, hm0.le]
  have hR1 : ∀ y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 :=
    fun y hy ↦ by linarith
  have hx0 : torusDist x x ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m := by
    rw [torusDist_self]
    exact hR0
  obtain ⟨Jf, hJfdef⟩ : ∃ Jf : ι → (ι → ZMod n) → 𝔼, Jf = fun ν z ↦ euclideanField J (z, ν) -
      (((U ⟨z, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (z + Pi.single ν 1)) -
        star ((U ⟨z, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v z)) := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : (ι → ZMod n) → 𝔼, ∀ y, g y =
      latticeLaplacianCLM 𝔼 (Pi.single · 1 : ι → ι → ZMod n) 1 (euclideanField v) y -
        ∑ ν, latticeDerivCLM 𝔼 (-(Pi.single · 1 : ι → ι → ZMod n)) 1 ν (Jf ν) y :=
    ⟨_, fun _ ↦ rfl⟩
  have hu : ∀ y, latticeLaplacianCLM 𝔼 (Pi.single · 1 : ι → ι → ZMod n) 1 (euclideanField v) y =
      ∑ ν, latticeDerivCLM 𝔼 (-(Pi.single · 1 : ι → ι → ZMod n)) 1 ν (Jf ν) y + g y := by
    intro y
    rw [hgdef y]
    abel
  have hgloc : ∀ y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      g y = f y + ∑ μ, (star (U ⟨y - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
          (euclideanField J (y - Pi.single μ 1, μ)) -
        (star (divergence (Pi.single · 1) (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y) +
          ∑ μ, star ((U ⟨y - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) *
            ((U ⟨y - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)) (euclideanField v y) := by
    intro y hy
    have h := latticeLaplacian_euclideanField_eq_codiff_add_of_covariantLaplacian_eq
      (Pi.single · 1 : ι → ι → ZMod n) U v J f y (heq y hy)
    rw [hgdef y, h, hJfdef]
    exact add_sub_cancel_left _ _
  have hJf : ∀ ν y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      ‖Jf ν y‖ ≤ M' := by
    intro ν y hy
    have hy' : torusDist x (y + Pi.single ν 1) ≤
        (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 := by
      linarith [(hstep y ν).1]
    have h1 := hop _ (euclideanField v (y + Pi.single ν 1)) a U₁ ha (hamp y ν (hR1 y hy))
      (hv _ hy')
    have h2 := hop (star ((U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1)) (euclideanField v y) a U₁ ha
      ((hstar _).trans_le (hamp y ν (hR1 y hy))) (hv y (hR1 y hy))
    simp only [hJfdef]
    rw [hM']
    calc _ ≤ ‖euclideanField J (y, ν)‖ + (‖((U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
          (euclideanField v (y + Pi.single ν 1))‖ + ‖star ((U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
          (euclideanField v y)‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ M + (a * U₁ + a * U₁) := add_le_add (hJ y ν (hR1 y hy)) (add_le_add h1 h2)
      _ = M + 2 * a * U₁ := by ring
  have hmm : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm0.ne'
  have hg : ∀ y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      ‖g y‖ ≤ G₁ / m := by
    intro y hy
    have hy' : ∀ μ, torusDist x (y - Pi.single μ 1) ≤
        (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 := fun μ ↦ by
      rw [sub_eq_add_neg]
      linarith [(hstep y μ).2]
    have hB : ∀ μ, ‖(U ⟨y - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ a / m := fun μ ↦
      hamp _ μ (hy' μ)
    have hsum : ‖∑ μ, (star (U ⟨y - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
        (euclideanField J (y - Pi.single μ 1, μ))‖ ≤ Fintype.card ι * (a / m * M) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _μ : ι, a / m * M := sum_le_sum fun μ _ ↦ by
            refine (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul ?_ (hJ _ μ (hy' μ)) (norm_nonneg _) (div_nonneg ha hm0.le))
            have hs1 := _root_.star_sub (U ⟨y - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) (1 : 𝔼 →L[ℂ] 𝔼)
            have hn := _root_.norm_star ((U ⟨y - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
            rw [hs1, _root_.star_one] at hn
            exact hn.le.trans (hB μ)
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    have hZ : ‖star (divergence (Pi.single · 1) (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y) +
        ∑ μ, star ((U ⟨y - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) *
          ((U ⟨y - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)‖ ≤
        b / m ^ 2 + Fintype.card ι * (a / m) ^ 2 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [_root_.norm_star (divergence (Pi.single · 1) (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y)]
        exact hdiv y hy
      · refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _μ : ι, (a / m) ^ 2 := sum_le_sum fun μ _ ↦ by
              rw [CStarRing.norm_star_mul_self
                (x := (U ⟨y - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1), sq]
              exact mul_self_le_mul_self (norm_nonneg _) (hB μ)
          _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    rw [hgloc y hy]
    calc _ ≤ ‖f y‖ + Fintype.card ι * (a / m * M) +
          (b / m ^ 2 + Fintype.card ι * (a / m) ^ 2) * (U₁ * m) :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hsum))
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hZ (hv y (hR1 y hy)) (norm_nonneg _) ((norm_nonneg _).trans hZ))))
      _ ≤ F₁ / m + Fintype.card ι * (a / m * M) +
          (b / m ^ 2 + Fintype.card ι * (a / m) ^ 2) * (U₁ * m) :=
        add_le_add (add_le_add (hf y hy) le_rfl) le_rfl
      _ = G₁ / m := by
        rw [hG₁]
        linear_combination (b + Fintype.card ι * a ^ 2) * U₁ * (m : ℝ)⁻¹ * hmm
  let χ' := torusCutoff m ((4 * Fintype.card ι + 2) * m) x
  let P : Set (ι → ZMod n) := {y | torusDist x y ≤ 4 * Fintype.card ι * m + 1}
  let P' : Set (ι → ZMod n) :=
    {y | torusDist x y ≤ Fintype.card ι * (4 * Fintype.card ι + 3) * m + 1}
  have hsuppχ' : ∀ y, χ' y ≠ 0 →
      torusDist x y ≤ Fintype.card ι * (4 * Fintype.card ι + 3) * m := by
    intro y hy
    have h := torusDist_le_of_torusCutoff_ne_zero hy
    have h' : (((4 * Fintype.card ι + 2) * m + (m - 1) : ℕ) : ℝ) ≤
        (4 * Fintype.card ι + 3) * m := by
      have : (4 * Fintype.card ι + 2) * m + (m - 1) ≤ (4 * Fintype.card ι + 3) * m := by
        have := Nat.sub_le m 1
        nlinarith only [this]
      exact_mod_cast this
    nlinarith only [h, h', hd0]
  have hP' : ∀ y, χ' y ≠ 0 →
      y ∈ P' ∧ ∀ ν, y + Pi.single ν 1 ∈ P' ∧ y + -Pi.single ν 1 ∈ P' := by
    intro y hy
    have h := hsuppχ' y hy
    exact ⟨show torusDist x y ≤ _ by linarith, fun ν ↦
      ⟨show torusDist x _ ≤ _ by linarith [(hstep y ν).1],
        show torusDist x _ ≤ _ by linarith [(hstep y ν).2]⟩⟩
  have hχ1 : ∀ y ∈ P, χ' y = 1 := by
    intro y hy
    apply torusCutoff_eq_one hm
    have hy' : torusDist x y ≤ 4 * Fintype.card ι * m + 1 := hy
    rw [hmc]
    push_cast
    nlinarith only [hy', hm1, hd0]
  have hR : ∀ y, torusDist x y ≤ Fintype.card ι * (4 * Fintype.card ι + 3) * m + 1 →
      torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m := by
    intro y hy
    nlinarith only [hy, hm1]
  have hG0 : 0 ≤ G₁ / m := (norm_nonneg _).trans (hg x hx0)
  have hgχ' : ∀ y, ‖χ' y • g y‖ ≤ G₁ / m := by
    intro y
    by_cases hy : χ' y = 0
    · rw [hy, zero_smul, norm_zero]
      exact hG0
    · rw [norm_smul, Real.norm_of_nonneg (torusCutoff_nonneg _ _ _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (torusCutoff_le_one hm _ _ _)).trans
        (hg y (hR y (by linarith [hsuppχ' y hy])))
  have hcut1' : ∀ y, |χ' y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (torusCutoff_nonneg _ _ _ _)]
    exact torusCutoff_le_one hm _ _ _
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hJf μ x hx0)
  have hq : (m : ℝ) ^ (1 - β) = m / m ^ β := by rw [Real.rpow_sub hm0, Real.rpow_one]
  have hr : (m : ℝ) ^ (2 - β) = m ^ 2 / m ^ β := by rw [Real.rpow_sub hm0, Real.rpow_two]
  have hp : (0 : ℝ) < (m : ℝ) ^ β := Real.rpow_pos_of_pos hm0 β
  have hβ1' : (1 : ℝ) - β ≠ 0 := by linarith
  have hVH : ∀ y (l : List (ι → ZMod n)),
      (∀ w ∈ l, ∃ ν, w = Pi.single ν 1 ∨ w = -Pi.single ν 1) → y ∈ P → y + l.sum ∈ P →
      ‖euclideanField v (y + l.sum) - euclideanField v y‖ ≤
        K * ((l.length : ℝ) / m) ^ β * m := by
    intro y l hl hy hy'
    refine (norm_apply_add_sum_sub_le_of_cutoff_eq (fun ν ↦ Pi.single ν 1)
      one_pos hm0 hβ0.le hβ1 χ' P' (fun y _ ↦ hu y) hcut1'
      (fun ν y ↦ abs_latticeDerivCLM_torusCutoff_le hm _ x y ν)
      (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hm _ x y) hP'
      (fun y hy ↦ hv y (by linarith [hR y hy])) (fun ν y hy ↦ hJf ν y (hR y hy)) hM'0 hgχ' hl
      (hχ1 y hy) (hχ1 _ hy')).trans_eq ?_
    rw [hq, hr, hK, one_mul, Real.div_rpow (Nat.cast_nonneg _) hm0.le]
    field_simp
  have hflux : ∀ (A₂ A₁ : 𝔼 →L[ℂ] 𝔼) (j₂ j₁ w₂ w₁ z₂ z₁ : 𝔼),
      (j₂ - ((A₂ - 1) w₂ - star (A₂ - 1) z₂)) - (j₁ - ((A₁ - 1) w₁ - star (A₁ - 1) z₁)) =
        (j₂ - j₁) - ((A₂ - A₁) w₂ + (A₁ - 1) (w₂ - w₁) -
          ((star (A₂ - 1) - star (A₁ - 1)) z₂ + star (A₁ - 1) (z₂ - z₁))) := by
    intro A₂ A₁ j₂ j₁ w₂ w₁ z₂ z₁
    simp only [_root_.sub_apply, map_sub, one_apply_eq_self]
    abel
  have hstar2 : ∀ A₂ A₁ : 𝔼 →L[ℂ] 𝔼, ‖star (A₂ - 1) - star (A₁ - 1)‖ = ‖A₂ - A₁‖ :=
    fun A₂ A₁ ↦ by
      have h := _root_.norm_star ((A₂ - 1) - (A₁ - 1))
      rw [_root_.star_sub, sub_sub_sub_cancel_right] at h
      exact h
  have hJfH : ∀ ν y (l : List (ι → ZMod n)),
      (∀ w ∈ l, ∃ ν, w = Pi.single ν 1 ∨ w = -Pi.single ν 1) →
      torusDist x y ≤ 4 * Fintype.card ι * m → torusDist x (y + l.sum) ≤ 4 * Fintype.card ι * m →
      ‖Jf ν (y + l.sum) - Jf ν y‖ ≤
        (JH + 2 * UH * U₁ + 2 * a * K) * ((l.length : ℝ) / m) ^ β := by
    intro ν y l hl hy hy'
    have hP1 : y ∈ P := show torusDist x y ≤ 4 * Fintype.card ι * m + 1 by linarith
    have hP2 : y + l.sum ∈ P :=
      show torusDist x (y + l.sum) ≤ 4 * Fintype.card ι * m + 1 by linarith
    have hP3 : y + Pi.single ν 1 ∈ P :=
      show torusDist x (y + Pi.single ν 1) ≤ 4 * Fintype.card ι * m + 1 by
        linarith [(hstep y ν).1]
    have hP4 : y + Pi.single ν 1 + l.sum ∈ P := by
      change torusDist x (y + Pi.single ν 1 + l.sum) ≤ 4 * Fintype.card ι * m + 1
      rw [add_right_comm y (Pi.single ν 1) l.sum]
      linarith [(hstep (y + l.sum) ν).1]
    have hv1 := hVH y l hl hP1 hP2
    have hv2 := hVH (y + Pi.single ν 1) l hl hP3 hP4
    rw [add_right_comm y (Pi.single ν 1) l.sum] at hv2
    have hRy : torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 := by
      linarith
    have hRy' : torusDist x (y + l.sum) ≤
        (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 := by
      linarith
    have hRy'' : torusDist x (y + l.sum + Pi.single ν 1) ≤
        (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 := by
      linarith [(hstep (y + l.sum) ν).1]
    have hU2 := hUH ν y l hl hy hy'
    have hA1 := hamp y ν hRy
    simp only [hJfdef]
    rw [hflux]
    calc _ ≤ ‖euclideanField J (y + l.sum, ν) - euclideanField J (y, ν)‖ +
          (‖((U ⟨y + l.sum, ν⟩ : 𝔼 →L[ℂ] 𝔼) - U ⟨y, ν⟩)
              (euclideanField v (y + l.sum + Pi.single ν 1))‖ +
            ‖((U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (y + l.sum + Pi.single ν 1) -
              euclideanField v (y + Pi.single ν 1))‖ +
            (‖(star ((U ⟨y + l.sum, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1) - star ((U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1))
                (euclideanField v (y + l.sum))‖ +
              ‖star ((U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
                (euclideanField v (y + l.sum) - euclideanField v y)‖)) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans
            (add_le_add (norm_add_le _ _) (norm_add_le _ _))))
      _ ≤ JH * ((l.length : ℝ) / m) ^ β +
          (UH * U₁ * ((l.length : ℝ) / m) ^ β + a * (K * ((l.length : ℝ) / m) ^ β) +
            (UH * U₁ * ((l.length : ℝ) / m) ^ β + a * (K * ((l.length : ℝ) / m) ^ β))) :=
          add_le_add (hJH ν y l hl hy hy') (add_le_add
            (add_le_add (hopr _ _ UH U₁ _ hU2 (hv _ hRy'')) (hop _ _ a _ ha hA1 hv2))
            (add_le_add (hopr _ _ UH U₁ _ ((hstar2 _ _).trans_le hU2) (hv _ hRy'))
              (hop _ _ a _ ha ((hstar _).trans_le hA1) hv1)))
      _ = (JH + 2 * UH * U₁ + 2 * a * K) * ((l.length : ℝ) / m) ^ β := by ring
  have hmain := (norm_latticeDerivCLM_apply_le_and_add_sum_sub_le_of_torusCutoff_holder hm hα0
    hαβ hβ0 hβ1 hu x (fun y hy ↦ hv y (hR1 y hy)) hg hJf hJfH μ).2 l hl hlm
  rw [← hK] at hmain
  have hsplit : ∀ y : ι → ZMod n,
      euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v) (y, μ) =
        latticeDerivCLM 𝔼 (Pi.single · 1 : ι → ι → ZMod n) 1 μ (euclideanField v) y +
          ((U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (y + Pi.single μ 1)) := by
    intro y
    rw [euclideanField_covariantDiffMatrix_mulVec, latticeDerivCLM_apply, inv_one, one_smul,
      _root_.sub_apply, one_apply_eq_self]
    abel
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hm4 : (m : ℝ) ≤ 4 * Fintype.card ι * m := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * Fintype.card ι by linarith) hm0.le
    linarith only [h]
  have hlen := torusDist_add_sum_le x hl
  have hxx : torusDist x x ≤ 4 * Fintype.card ι * m := by
    rw [torusDist_self]
    positivity
  have hxl : torusDist x (x + l.sum) ≤ 4 * Fintype.card ι * m := by
    linarith only [hlen, hlm, hm4]
  have hPμ : x + Pi.single μ 1 ∈ P := by
    change torusDist x (x + Pi.single μ 1) ≤ 4 * Fintype.card ι * m + 1
    have h := (hstep x μ).1
    rw [torusDist_self] at h
    linarith only [h, hm4, hm0]
  have hPμl : x + Pi.single μ 1 + l.sum ∈ P := by
    change torusDist x (x + Pi.single μ 1 + l.sum) ≤ 4 * Fintype.card ι * m + 1
    rw [add_right_comm]
    linarith only [(hstep (x + l.sum) μ).1, hlen, hlm, hm4]
  have hRx : torusDist x (x + l.sum + Pi.single μ 1) ≤
      (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 := by
    linarith only [(hstep (x + l.sum) μ).1, hlen, hlm, hm4, h4R]
  have hv2 := hVH (x + Pi.single μ 1) l hl hPμ hPμl
  rw [add_right_comm] at hv2
  have hU2 := hUH μ x l hl hxx hxl
  have hA1 := hamp x μ (hR1 x hx0)
  have hcorr : ‖((U ⟨x + l.sum, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
        (euclideanField v (x + l.sum + Pi.single μ 1)) -
      ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (x + Pi.single μ 1))‖ ≤
      (UH * U₁ + a * K) * ((l.length : ℝ) / m) ^ β := by
    have e : ((U ⟨x + l.sum, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
          (euclideanField v (x + l.sum + Pi.single μ 1)) -
        ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (x + Pi.single μ 1)) =
        ((U ⟨x + l.sum, μ⟩ : 𝔼 →L[ℂ] 𝔼) - U ⟨x, μ⟩)
            (euclideanField v (x + l.sum + Pi.single μ 1)) +
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (x + l.sum + Pi.single μ 1) -
            euclideanField v (x + Pi.single μ 1)) := by
      simp only [_root_.sub_apply, map_sub, one_apply_eq_self]
      abel
    rw [e]
    have h1 := hopr _ _ UH U₁ _ hU2 (hv _ hRx)
    have h2 := hop _ _ a _ ha hA1 hv2
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hU₁0 : 0 ≤ U₁ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hv x (hR1 x hx0))) hm0
  have hG₁0 : 0 ≤ G₁ := by
    have h := mul_nonneg hG0 hm0.le
    rwa [div_mul_cancel₀ _ hm0.ne'] at h
  have hK0 : 0 ≤ K := by
    have h1β : 0 < 1 - β := by linarith only [hβ1]
    have h1 := mul_nonneg hd0 hU₁0
    have h2 := mul_nonneg hd0 hM'0
    rw [hK]
    exact add_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) h1β.le) hd0)
      (by linarith only [hM'0, hU₁0])) (mul_nonneg (by norm_num)
        (by linarith only [hU₁0, hG₁0, h1, h2]))
  have hUH0 : 0 ≤ UH := by
    have hl1 : ∀ w ∈ [(Pi.single μ 1 : ι → ZMod n)], ∃ ν,
        w = (Pi.single ν 1 : ι → ZMod n) ∨ w = -Pi.single ν 1 :=
      fun w hw ↦ ⟨μ, Or.inl (List.mem_singleton.1 hw)⟩
    have hd := torusDist_add_sum_le x hl1
    rw [List.length_singleton, Nat.cast_one] at hd
    have h := (norm_nonneg _).trans
      (hUH μ x [(Pi.single μ 1 : ι → ZMod n)] hl1 hxx (by linarith only [hd, hm4, hm1]))
    rw [List.length_singleton, Nat.cast_one] at h
    have h2 := nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by positivity) β)
    have h3 := mul_nonneg h2 hm0.le
    rwa [div_mul_cancel₀ _ hm0.ne'] at h3
  have hc0 : 0 ≤ UH * U₁ + a * K := add_nonneg (mul_nonneg hUH0 hU₁0) (mul_nonneg ha hK0)
  have hrβα : ((l.length : ℝ) / m) ^ β ≤ ((l.length : ℝ) / m) ^ α :=
    Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (Nat.cast_nonneg _) hm0.le)
      ((div_le_one hm0).2 hlm) hα0 hαβ.le
  have hcorr' := hcorr.trans ((mul_le_mul_of_nonneg_left hrβα hc0).trans_eq (mul_comm _ _))
  rw [hsplit (x + l.sum), hsplit x, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add hmain hcorr').trans_eq (by ring))

end Flat

/-- The constant of the local Hölder bound: with `M' = T + 2 a u`, `G = φ + d a T + (b + d a²) u`
and `K = q d (M' + 2 u) + 6 (u + G + 2 d u + d M')`, the constant of
`norm_covariantDiff_add_sum_sub_le_of_covariantLaplacian_eq_codiff_holder` at `JH = H T + TH + 2 T`,
`UH = H` is at most `C (u + T + TH + φ)` for `a, b ≤ 1`, `H ≤ Hb`. -/
theorem localMixedHolderBound_le_mul {d q α β u T TH φ a b H Hb G K : ℝ} (hd : 0 ≤ d)
    (hq : 0 ≤ q) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1) (hu : 0 ≤ u) (hT : 0 ≤ T)
    (hTH : 0 ≤ TH) (hφ : 0 ≤ φ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hH0 : 0 ≤ H) (hHb : H ≤ Hb) (hG : G = φ + d * (a * T) + (b + d * a ^ 2) * u)
    (hK : K = q * d * ((T + 2 * a * u) + 2 * u) + 6 * (u + G + 2 * d * u + d * (T + 2 * a * u))) :
    (8 / β + 11 / (1 - β)) * d * ((T + 2 * a * u) + ((H * T + (TH + 2 * T)) + 2 * H * u +
        2 * a * K) + 4 * u + 2 * K) + 32 / (1 - α) * (u + G + 2 * d * u + d * (T + 2 * a * u)) +
        (H * u + a * K) ≤
      ((8 / β + 11 / (1 - β)) * d * (9 + 3 * Hb + 4 * (4 * q * d + 6 * (2 + 5 * d))) +
        32 / (1 - α) * (2 + 5 * d) + (Hb + 4 * q * d + 6 * (2 + 5 * d))) * (u + T + TH + φ) := by
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
  have hau : a * u ≤ u := mul_le_of_le_one_left hu ha1
  have hau0 : 0 ≤ a * u := mul_nonneg ha0 hu
  have haT : a * T ≤ T := mul_le_of_le_one_left hT ha1
  have hM' : T + 2 * a * u ≤ 2 * (u + T + TH + φ) := by linarith
  have hG0 : 0 ≤ G := by
    rw [hG]
    exact add_nonneg (add_nonneg hφ (mul_nonneg hd (mul_nonneg ha0 hT)))
      (mul_nonneg (add_nonneg hb0 (mul_nonneg hd (sq_nonneg a))) hu)
  have hG' : G ≤ (1 + d) * (u + T + TH + φ) := by
    have h1 : d * (a * T) ≤ d * T := mul_le_mul_of_nonneg_left haT hd
    have h2 : (b + d * a ^ 2) * u ≤ (1 + d) * u :=
      mul_le_mul_of_nonneg_right (add_le_add hb1 (mul_le_of_le_one_right hd ha2)) hu
    rw [hG]
    linarith [mul_nonneg hd hu, mul_nonneg hd hTH, mul_nonneg hd hφ, mul_nonneg hd hT]
  have hdu : d * u ≤ d * (u + T + TH + φ) := mul_le_mul_of_nonneg_left (by linarith) hd
  have hdM : d * (T + 2 * a * u) ≤ d * (2 * (u + T + TH + φ)) := mul_le_mul_of_nonneg_left hM' hd
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ q * d * ((T + 2 * a * u) + 2 * u) :=
      mul_nonneg (mul_nonneg hq hd) (by linarith)
    have h2 : 0 ≤ d * u := mul_nonneg hd hu
    have h3 : 0 ≤ d * (T + 2 * a * u) := mul_nonneg hd (by linarith)
    rw [hK]
    linarith
  have hK' : K ≤ (4 * q * d + 6 * (2 + 5 * d)) * (u + T + TH + φ) := by
    have h1 : q * d * ((T + 2 * a * u) + 2 * u) ≤ q * d * (4 * (u + T + TH + φ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hq hd)
    rw [hK]
    linarith
  have hHT : H * T ≤ Hb * (u + T + TH + φ) := (mul_le_mul_of_nonneg_right hHb hT).trans
    (mul_le_mul_of_nonneg_left (by linarith) (hH0.trans hHb))
  have hHu : H * u ≤ Hb * (u + T + TH + φ) := (mul_le_mul_of_nonneg_right hHb hu).trans
    (mul_le_mul_of_nonneg_left (by linarith) (hH0.trans hHb))
  have haK : a * K ≤ K := mul_le_of_le_one_left hK0 ha1
  have hin : (T + 2 * a * u) + ((H * T + (TH + 2 * T)) + 2 * H * u + 2 * a * K) + 4 * u + 2 * K ≤
      (9 + 3 * Hb + 4 * (4 * q * d + 6 * (2 + 5 * d))) * (u + T + TH + φ) := by
    linarith
  have hsec : u + G + 2 * d * u + d * (T + 2 * a * u) ≤ (2 + 5 * d) * (u + T + TH + φ) := by
    linarith
  have hP : 0 ≤ (8 / β + 11 / (1 - β)) * d := mul_nonneg (add_nonneg
    (div_nonneg (by norm_num) hβ.le) (div_nonneg (by norm_num) (by linarith only [hβ1]))) hd
  have hP2 : 0 ≤ 32 / (1 - α) := div_nonneg (by norm_num) (by linarith only [hα1])
  have hlast : H * u + a * K ≤ (Hb + 4 * q * d + 6 * (2 + 5 * d)) * (u + T + TH + φ) := by
    linarith only [hHu, haK, hK']
  calc _ ≤ (8 / β + 11 / (1 - β)) * d *
        ((9 + 3 * Hb + 4 * (4 * q * d + 6 * (2 + 5 * d))) * (u + T + TH + φ)) +
        32 / (1 - α) * ((2 + 5 * d) * (u + T + TH + φ)) +
        (Hb + 4 * q * d + 6 * (2 + 5 * d)) * (u + T + TH + φ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hin hP)
        (mul_le_mul_of_nonneg_left hsec hP2)) hlast
    _ = _ := by ring

/-- **A transport close to `1` moves a vector by little**: if `‖T - 1‖ ≤ r ≤ 1`,
`‖a' - a‖ ≤ H r` with `H ≥ 0` and `‖a‖ ≤ V`, then `‖T a' - a‖ ≤ (V + 2 H) r`. -/
theorem norm_apply_sub_le_of_norm_sub_one_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (T : E →L[𝕜] E) {a' a : E} {r V H : ℝ}
    (hT : ‖T - 1‖ ≤ r) (hr1 : r ≤ 1) (hH : 0 ≤ H) (ha' : ‖a' - a‖ ≤ H * r) (ha : ‖a‖ ≤ V) :
    ‖T a' - a‖ ≤ (V + 2 * H) * r := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hT
  have e : T a' - a = (T - 1) a' + (a' - a) := by
    rw [_root_.sub_apply, one_apply_eq_self]
    abel
  have h1 : ‖a'‖ ≤ V + H :=
    (norm_le_insert' a' a).trans (add_le_add ha (ha'.trans (mul_le_of_le_one_right hH hr1)))
  rw [e]
  calc ‖(T - 1) a' + (a' - a)‖ ≤ ‖T - 1‖ * ‖a'‖ + H * r :=
        (norm_add_le _ _).trans (add_le_add ((T - 1).le_opNorm a') ha')
    _ ≤ r * (V + H) + H * r := add_le_add (mul_le_mul hT h1 (norm_nonneg _) hr0) le_rfl
    _ = (V + 2 * H) * r := by ring

section Plaquette

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The local transported Hölder bound for the covariant Laplace equation with a Hölder site
source, from plaquettes alone** (the local step of T. Bałaban, CMP 99 (1985), 389, (3.45), p. 398,
for a source `∇_ν t`; not (3.45) itself): there is `ε₀ > 0` and, for all `0 ≤ α < β < 1`, a
constant `C` depending on `d`, `κ`, `α` and `β` only, such that under the hypotheses of
`exists_norm_covariantDiff_le_of_covariantLaplacian_eq_covariantDiff_holder` (with its `β` the
Hölder exponent of `t`), for every word `q` from `x₀` of length at most `m`,
`‖T_q (D w)(x₀_q, μ) - (D w)(x₀, μ)‖ ≤ C (W / m + T + TH + m F) (|q| / m)^α`. Proof: in the local
gauge of `exists_local_gauge_holder_of_plaquette_le`,
`norm_covariantDiff_add_sum_sub_le_of_covariantLaplacian_eq_codiff_holder` bounds the flat
difference along `q`, the transport is within `|q| C ε / m` of `1`
(`norm_pathHolonomy_sub_one_le`), and the value at `x₀` is the bound of that theorem; the
transported difference is gauge covariant (`norm_pathHolonomy_gaugeLink_apply_sub`). -/
theorem exists_norm_pathHolonomy_covariantDiff_sub_le_of_laplacian_eq_holder
    [Nonempty ι] :
    ∃ ε₀ > 0, ∀ α β : ℝ, 0 ≤ α → α < β → β < 1 → ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      2 * ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m) + 4 ≤ n →
      ∀ (x₀ : ι → ZMod n) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox (fun ν ↦ x₀ ν -
            (((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m : ℕ) : ZMod n))
          (2 * ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m) + 2) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / m ^ 2) →
      ∀ (w t : (ι → ZMod n) × κ → ℂ) (f : (ι → ZMod n) → 𝔼) (ν : ι) (W T TH F : ℝ), 0 ≤ TH →
      (∀ y, torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
        euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ w) y =
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ t) (y, ν) +
          f y) →
      (∀ y, torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 →
        ‖euclideanField w y‖ ≤ W) →
      (∀ y, torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 2 →
        ‖euclideanField t y‖ ≤ T) →
      (∀ y, torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
        ‖f y‖ ≤ F) →
      (∀ y (q : List (ι × Bool)), torusDist x₀ y ≤ 4 * Fintype.card ι * m + 1 →
        torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q) ≤
          4 * Fintype.card ι * m + 1 → (q.length : ℝ) ≤ m →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
          euclideanField t y‖ ≤ TH * ((q.length : ℝ) / m) ^ β) →
      ∀ (μ : ι) (q : List (ι × Bool)), (q.length : ℝ) ≤ m →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x₀ q : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼)
          (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x₀ q, μ)) -
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w)
          (x₀, μ)‖ ≤
        C * (W / m + T + TH + m * F) * ((q.length : ℝ) / m) ^ α := by
  obtain ⟨εV, hεV₀, HV⟩ :=
    exists_norm_covariantDiff_le_of_covariantLaplacian_eq_covariantDiff_holder (κ := κ) (ι := ι)
  obtain ⟨ε₁, hε₁, Cg, hCg, hpkg⟩ := LatticeGauge.exists_local_gauge_holder_of_plaquette_le
    (𝔼 →L[ℂ] 𝔼) (ι := ι) (4 * Fintype.card ι + 1)
  refine ⟨min εV (min ε₁ (min 1 (1 / (Cg + 1)))),
    lt_min hεV₀ (lt_min hε₁ (lt_min one_pos (by positivity))), fun α β hα0 hαβ hβ1 ↦ ?_⟩
  have hβ0 : 0 < β := lt_of_le_of_lt hα0 hαβ
  obtain ⟨CV, hCV, HVβ⟩ := HV β hβ0 hβ1
  have h1β : 0 < 1 - β := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ 32 / (1 - β) := div_nonneg (by norm_num) h1β.le
  refine ⟨CV + 2 * ((8 / β + 11 / (1 - β)) * Fintype.card ι *
      (9 + 3 * ((2 * Fintype.card ι * (32 / (1 - β)) + 6 * (1 + 2 * Fintype.card ι)) +
        (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) * 13) +
        4 * (4 * (32 / (1 - β)) * Fintype.card ι + 6 * (2 + 5 * Fintype.card ι))) +
      32 / (1 - α) * (2 + 5 * Fintype.card ι) +
      (((2 * Fintype.card ι * (32 / (1 - β)) + 6 * (1 + 2 * Fintype.card ι)) +
        (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) * 13) +
        4 * (32 / (1 - β)) * Fintype.card ι + 6 * (2 + 5 * Fintype.card ι))),
    add_nonneg hCV (by positivity),
    fun n _ m hm hn x₀ U ε hε0 hε hU w t f ν W T TH F hTH heq hw ht hf hHt μ q hq ↦ ?_⟩
  have hεV : ε ≤ εV := hε.trans (min_le_left _ _)
  have hεε : ε ≤ ε₁ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε1 : ε ≤ 1 :=
    hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCε : Cg * ε ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < Cg + 1)).1
      (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    linarith only [h1, hε0]
  obtain ⟨g, hamp, hdivg, hHol⟩ := hpkg n m hm hn x₀ U ε hε0 hεε hU
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hCg0 : 0 ≤ Cg * ε := mul_nonneg hCg hε0
  have hR0 : (0 : ℝ) ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m := by positivity
  have hx0 : torusDist x₀ x₀ = 0 := torusDist_self x₀
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hw x₀ (by rw [hx0]; positivity))
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (ht x₀ (by rw [hx0]; positivity))
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hf x₀ (by rw [hx0]; positivity))
  have hstep : ∀ (y : ι → ZMod n) (ν' : ι),
      torusDist x₀ (y + Pi.single ν' 1) ≤ torusDist x₀ y + 1 := fun y ν' ↦
    (torusDist_triangle x₀ y _).trans (add_le_add le_rfl (torusDist_add_single_le y ν'))
  have h4R : (4 * Fintype.card ι * m : ℝ) + m ≤
      (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 2 * m := by
    nlinarith [mul_nonneg (sq_nonneg (8 * (Fintype.card ι : ℝ) - 1)) hm0.le, hm0.le]
  have hA : ∀ y : ι → ZMod n,
      torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 + 2 * m →
      torusDist y x₀ ≤ ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 : ℕ) : ℝ) * m + 1 := by
    intro y hy
    rw [torusDist_comm]
    push_cast
    linarith only [hy, hm0]
  have hD : ∀ y : ι → ZMod n,
      torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      torusDist y x₀ ≤ ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 : ℕ) : ℝ) * m := by
    intro y hy
    rw [torusDist_comm]
    push_cast
    linarith only [hy, hm0]
  have hHr : ∀ y : ι → ZMod n, torusDist x₀ y ≤ 4 * Fintype.card ι * m →
      torusDist x₀ y ≤ ((4 * Fintype.card ι + 1 : ℕ) : ℝ) * m := by
    intro y hy
    push_cast
    linarith only [hy, hm0]
  have h4R' :
      (4 * Fintype.card ι * m : ℝ) ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m := by
    nlinarith [mul_nonneg (sq_nonneg (8 * (Fintype.card ι : ℝ) - 1)) hm0.le, hm0.le]
  obtain ⟨Hc, hHc⟩ : ∃ Hc : ℝ, Hc = (2 * Fintype.card ι * (32 / (1 - β)) +
      6 * (1 + 2 * Fintype.card ι)) * (Cg * ε) + (Fintype.card ι * (32 / (1 - β)) +
      6 * Fintype.card ι) * (ε + 12 * (Cg * ε) ^ 2) := ⟨_, rfl⟩
  have hHc0 : 0 ≤ Hc := by rw [hHc]; positivity
  have hHcb : Hc ≤ (2 * Fintype.card ι * (32 / (1 - β)) + 6 * (1 + 2 * Fintype.card ι)) +
      (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) * 13 := by
    have hA0 : 0 ≤ 2 * (Fintype.card ι : ℝ) * (32 / (1 - β)) + 6 * (1 + 2 * Fintype.card ι) := by
      positivity
    have hB0 : 0 ≤ (Fintype.card ι : ℝ) * (32 / (1 - β)) + 6 * Fintype.card ι := by positivity
    have hsq : (Cg * ε) ^ 2 ≤ 1 := pow_le_one₀ hCg0 hCε
    have h1 := mul_le_mul_of_nonneg_left hCε hA0
    have h2 : ((Fintype.card ι : ℝ) * (32 / (1 - β)) + 6 * Fintype.card ι) *
        (ε + 12 * (Cg * ε) ^ 2) ≤
          ((Fintype.card ι : ℝ) * (32 / (1 - β)) + 6 * Fintype.card ι) * 13 :=
      mul_le_mul_of_nonneg_left (by linarith only [hε1, hsq]) hB0
    rw [hHc]
    linarith only [h1, h2]
  have hrp : ∀ c L : ℝ, 0 ≤ L → c * (m : ℝ) ^ (-1 - β) * L ^ β = c / m * (L / m) ^ β := by
    intro c L hL
    rw [sub_eq_add_neg, Real.rpow_add hm0, Real.rpow_neg_one, Real.rpow_neg hm0.le,
      Real.div_rpow hL hm0.le]
    ring
  obtain ⟨Jt, hJt⟩ : ∃ Jt : ((ι → ZMod n) × ι) × κ → ℂ, Jt = fun b ↦
      (if b.1.2 = ν then -((U ⟨b.1.1, b.1.2⟩ : 𝔼 →L[ℂ] 𝔼)
        (euclideanField t (b.1.1 + Pi.single b.1.2 1))) else 0) b.2 := ⟨_, rfl⟩
  have hJte : ∀ (z : ι → ZMod n) (ν' : ι), euclideanField Jt (z, ν') =
      if ν' = ν then -((U ⟨z, ν'⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField t (z + Pi.single ν' 1)))
      else 0 := by
    intro z ν'
    rw [hJt]
    rfl
  have heqJ : ∀ y, torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ w) y =
      euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ Jt) y +
        f y := by
    intro y hy
    rw [heq y hy, euclideanField_covariantDiffMatrix_mulVec_eq_conjTranspose_mulVec, hJt]
  have hUt : ∀ (z : ι → ZMod n) (ν' : ι),
      (gaugeLink g U ⟨z, ν'⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField (gaugeField g t) (z + Pi.single ν' 1)) =
        (g z : 𝔼 →L[ℂ] 𝔼) ((U ⟨z, ν'⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField t (z + Pi.single ν' 1))) := by
    intro z ν'
    have h1 := euclideanField_covariantDiffMatrix_gaugeLink_mulVec g U t z ν'
    rw [euclideanField_covariantDiffMatrix_mulVec, euclideanField_covariantDiffMatrix_mulVec,
      euclideanField_gaugeField g t z, map_sub] at h1
    exact sub_left_inj.1 h1
  have hJg : ∀ z : ι → ZMod n, euclideanField (gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) Jt)
      (z, ν) = -((gaugeLink g U ⟨z, ν⟩ : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (gaugeField g t) (z + Pi.single ν 1))) := by
    intro z
    have h1 : euclideanField (gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) Jt) (z, ν) =
        (g z : 𝔼 →L[ℂ] 𝔼) (euclideanField Jt (z, ν)) := euclideanField_gaugeField _ _ _
    rw [h1, hJte, ite_eq_left rfl, map_neg, hUt]
  have hJn : ∀ z ν', ν' ≠ ν →
      euclideanField (gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) Jt) (z, ν') = 0 := by
    intro z ν' hν'
    have h1 : euclideanField (gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) Jt) (z, ν') =
        (g z : 𝔼 →L[ℂ] 𝔼) (euclideanField Jt (z, ν')) := euclideanField_gaugeField _ _ _
    rw [h1, hJte, ite_eq_right hν', map_zero]
  have hts : ∀ y, torusDist x₀ y ≤ 4 * Fintype.card ι * m + 1 →
      ‖euclideanField (gaugeField g t) y‖ ≤ T := fun y hy ↦ by
    rw [norm_euclideanField_gaugeField]
    exact ht y (by linarith only [hy, h4R'])
  have hUH' : ∀ ν' (y : ι → ZMod n) (l : List (ι → ZMod n)),
      (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
      torusDist x₀ y ≤ 4 * Fintype.card ι * m →
      torusDist x₀ (y + l.sum) ≤ 4 * Fintype.card ι * m →
      ‖(gaugeLink g U ⟨y + l.sum, ν'⟩ : 𝔼 →L[ℂ] 𝔼) - gaugeLink g U ⟨y, ν'⟩‖ ≤
        Hc / m * ((l.length : ℝ) / m) ^ β := by
    intro ν' y l hl hy hy'
    exact (hHol β hβ0.le hβ1 ν' y l hl (hHr y hy) (hHr _ hy')).trans_eq
      (by rw [hHc]; exact hrp _ _ (Nat.cast_nonneg _))
  have hJH' : ∀ ν' (y : ι → ZMod n) (l : List (ι → ZMod n)),
      (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
      torusDist x₀ y ≤ 4 * Fintype.card ι * m →
      torusDist x₀ (y + l.sum) ≤ 4 * Fintype.card ι * m →
      ‖euclideanField (gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) Jt) (y + l.sum, ν') -
          euclideanField (gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) Jt) (y, ν')‖ ≤
        (Hc * T + (TH + 2 * T)) * ((l.length : ℝ) / m) ^ β := by
    intro ν' y l hl hy hy'
    have hr0 : 0 ≤ ((l.length : ℝ) / m) ^ β := Real.rpow_nonneg (by positivity) _
    by_cases hν' : ν' = ν
    · rw [hν']
      have hz : torusDist x₀ (y + Pi.single ν 1) ≤ 4 * Fintype.card ι * m + 1 := by
        linarith only [hy, hstep y ν]
      have hz' : torusDist x₀ (y + Pi.single ν 1 + l.sum) ≤ 4 * Fintype.card ι * m + 1 := by
        rw [add_right_comm]
        linarith only [hy', hstep (y + l.sum) ν]
      have hT' := norm_euclideanField_add_sum_sub_le_of_pathHolonomy hm hβ0.le hβ1.le hCε hTH
        (gaugeLink g U) (gaugeField g t) x₀
        (fun l' hl' ↦ hamp l' (hA l'.site (by rw [torusDist_comm]; linarith only [hl', h4R])))
        hts (fun y' q hy₁ hy₂ hq ↦
          (norm_pathHolonomy_gaugeLink_apply_gaugeField_sub g U t y' q).trans_le
            (hHt y' q hy₁ hy₂ hq)) (y + Pi.single ν 1) l hl hz hz'
      rw [add_right_comm] at hT'
      rw [hJg, hJg, neg_sub_neg, norm_sub_rev]
      have h1 := mul_le_mul (hUH' ν y l hl hy hy')
        (hts (y + l.sum + Pi.single ν 1) (by linarith only [hy', hstep (y + l.sum) ν]))
        (norm_nonneg _)
        ((norm_nonneg _).trans (hUH' ν y l hl hy hy'))
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_self hHc0 hm1) hr0) hT0
      refine (norm_apply_sub_unitary_apply_le _ (gaugeLink g U ⟨y, ν⟩) _ _).trans ?_
      linarith only [h1, h2, hT']
    · rw [hJn _ _ hν', hJn _ _ hν', sub_zero, norm_zero]
      positivity
  have hval := HVβ n m hm hn x₀ U ε hε0 hεV hU w t f ν W T TH F hTH heq hw ht hf hHt μ
  obtain ⟨lq, hlq⟩ : ∃ lq : List (ι → ZMod n), lq = q.map fun s ↦
      if s.2 then (Pi.single · 1 : ι → ι → ZMod n) s.1 else -(Pi.single · 1 : ι → ι → ZMod n) s.1 :=
    ⟨_, rfl⟩
  have hlqs : ∀ v ∈ lq, ∃ ν', v = Pi.single ν' 1 ∨ v = -Pi.single ν' 1 := by
    intro v hv
    rw [hlq, List.mem_map] at hv
    obtain ⟨⟨ν', b⟩, -, rfl⟩ := hv
    cases b
    · exact ⟨ν', Or.inr rfl⟩
    · exact ⟨ν', Or.inl rfl⟩
  have hlql : (lq.length : ℝ) = q.length := by rw [hlq, List.length_map]
  have hend : pathEnd (Pi.single · 1 : ι → ι → ZMod n) x₀ q = x₀ + lq.sum := by
    rw [pathEnd_eq_add_sum, hlq]
  have keyH := norm_covariantDiff_add_sum_sub_le_of_covariantLaplacian_eq_codiff_holder
    (m := m)
    (by omega) hα0 hαβ hβ0 hβ1 hCg0 (gaugeLink g U) (gaugeField g w)
    (gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) Jt) (fun y ↦ (g y : 𝔼 →L[ℂ] 𝔼) (f y)) x₀
    (U₁ := W / m) (F₁ := m * F) (M := T) (b := Cg * ε ^ 2) (JH := Hc * T + (TH + 2 * T))
    (UH := Hc) rfl rfl rfl
    (fun y hy ↦ euclideanField_covariantLaplacian_gaugeLink_eq g U w Jt f y (heqJ y hy))
    (fun y hy ↦ by
      rw [norm_euclideanField_gaugeField, div_mul_cancel₀ W hm0.ne']
      exact hw y hy)
    (fun y ν' hy ↦ by
      rw [norm_euclideanField_gaugeField, hJte]
      by_cases h : ν' = ν
      · rw [ite_eq_left h, norm_neg, Unitary.norm_map]
        exact ht _ (by linarith only [hy, hstep y ν'])
      · rw [ite_eq_right h, norm_zero]
        exact hT0)
    (fun y hy ↦ by
      rw [Unitary.norm_map, mul_div_cancel_left₀ F hm0.ne']
      exact hf y hy)
    (fun y ν' hy ↦ hamp ⟨y, ν'⟩ (hA y (by linarith only [hy, hm0])))
    (fun y hy ↦ hdivg y (hD y hy)) hJH' hUH' μ lq hlqs (hlql.trans_le hq)
  have hb1 : Cg * ε ^ 2 ≤ 1 := by
    have e : Cg * ε ^ 2 = Cg * ε * ε := by ring
    rw [e]
    exact (mul_le_mul hCε hε1 hε0 zero_le_one).trans_eq (one_mul 1)
  have hlen : (q.length : ℝ) / m ≤ 1 := (div_le_one hm0).2 hq
  have hr0 : 0 ≤ ((q.length : ℝ) / m) ^ α := Real.rpow_nonneg (by positivity) _
  have hr1 : ((q.length : ℝ) / m) ^ α ≤ 1 := Real.rpow_le_one (by positivity) hlen hα0
  rw [hlql] at keyH
  have hHB := localMixedHolderBound_le_mul hd0 hq0 (by linarith : α < 1) hβ0 hβ1
    (div_nonneg hW0 hm0.le) hT0 hTH (mul_nonneg hm0.le hF0) hCg0 hCε (by positivity) hb1 hHc0
    hHcb rfl rfl
  have hHB' := keyH.trans (mul_le_mul_of_nonneg_left hHB hr0)
  have hTq : ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) (gaugeLink g U) x₀ q :
      unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ ((q.length : ℝ) / m) ^ α := by
    have h1 : ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) (gaugeLink g U) x₀ q :
        unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ q.length * (Cg * ε / m) :=
      norm_pathHolonomy_sub_one_le fun l' hl' ↦ hamp l' (hA l'.site (by
        have h3 := torusDist_le_of_mem_pathLinks hl'
        linarith only [h3, hq, hR0, hm0, torusDist_comm x₀ l'.site]))
    have e : (q.length : ℝ) * (Cg * ε / m) = Cg * ε * ((q.length : ℝ) / m) := by ring
    rw [e] at h1
    exact h1.trans ((mul_le_of_le_one_left (by positivity) hCε).trans
      (Real.self_le_rpow_of_le_one (by positivity) hlen (by linarith)))
  have hcov : ∀ y, euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True)
      (gaugeLink g U) *ᵥ gaugeField g w) (y, μ) = (g y : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w) (y, μ)) :=
    fun y ↦ euclideanField_covariantDiffMatrix_gaugeLink_mulVec g U w y μ
  have ha : ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True)
      (gaugeLink g U) *ᵥ gaugeField g w) (x₀, μ)‖ ≤ CV * (W / m + T + TH + m * F) := by
    rw [hcov, Unitary.norm_map]
    exact hval
  rw [← hend] at hHB'
  have htr := norm_apply_sub_le_of_norm_sub_one_le _ hTq hr1 (by positivity)
    (hHB'.trans_eq (mul_comm _ _)) ha
  rw [hcov, hcov] at htr
  exact (norm_pathHolonomy_gaugeLink_apply_sub g U (fun y ↦ euclideanField
    (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w) (y, μ)) x₀ q).symm.trans_le
    (htr.trans_eq (by ring))

end Plaquette

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_covariantDiff_add_sum_sub_le_of_covariantLaplacian_eq_codiff_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_covariantDiff_add_sum_sub_le_of_covariantLaplacian_eq_codiff_holder

/-- info:
'LatticeGauge.Multiscale.localMixedHolderBound_le_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.localMixedHolderBound_le_mul

/-- info:
'LatticeGauge.Multiscale.norm_apply_sub_le_of_norm_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_apply_sub_le_of_norm_sub_one_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_sub_le_of_laplacian_eq_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_sub_le_of_laplacian_eq_holder
