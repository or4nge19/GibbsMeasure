/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LinearisedAverage
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion

/-!
# The linearised block average on gauge directions

The linearised double-contour average `linearisedBlockAverage e W L y μ` of
`GibbsMeasure.Model.LatticeGauge.LinearisedAverage` acts on fields `Y` on the links. On the
**gauge directions** `∇_W λ (l) = λ(l.site) - Ad(W l) λ(l.target)` (`gaugeGenerator`) of a field
`λ` on the sites:

* the linearised transport telescopes, `h_w(∇_W λ) = λ(x) - Ad(W(w)) λ(end w)`
  (`pathHolonomyDeriv_gaugeGenerator`);
* hence, the loops of the average being closed at `y` with weights summing to `1`,
  `q(∇_W λ) = λ(y) - Ad(W(c)) λ(y + L e_μ) + ∑ₜ wₜ (λ(y) - Ad(W(loop t)) λ(y))`
  (`linearisedBlockAverage_gaugeGenerator`), `c` the straight path of `L` steps;
* and, with `‖Ad u z - z‖ ≤ 2 ‖u - 1‖ ‖z‖` (`LatticeGauge.norm_unitaryConj_sub_le`), at a
  background with plaquettes within `a₀` of `1`, `q(∇_W λ)` is the coarse gauge direction of the
  restriction of `λ` to the base points up to `2 ((d + 1) L)² a₀ ‖λ(y)‖`
  (`norm_linearisedBlockAverage_gaugeGenerator_sub_le`).

This is the averaged complex `Q(W) ∇_W = ∇̄ Q′` at a background (CMP 99 (1985), 389, (3.18), at
`U = W`) for the double-contour average, with `Q′` the restriction to the base points of the
loops: the site kernel of the field average on gauge directions is the restriction, not an
average over the block. Every linearised average is bounded,
`‖q(Y)‖ ≤ (2 d + 3) L sup ‖Y‖` (`norm_linearisedBlockAverage_le`).
-/

@[expose] public section

open Finset Complex

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

section Gauge

variable [AddGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **The gauge direction** of a field `λ` on the sites at the background `W`:
`∇_W λ (l) = λ(l.site) - Ad(W l) λ(l.site + e l.dir)`, the covariant gradient. -/
noncomputable def gaugeGenerator (lam : X → selfAdjoint A) : LatticeLink X ι → selfAdjoint A :=
  fun l ↦ ⟨(lam l.site : A) - unitaryConj (W l) (lam (l.site + e l.dir)),
    (lam l.site).2.sub (isSelfAdjoint_unitaryConj _ (lam _).2)⟩

theorem coe_gaugeGenerator (lam : X → selfAdjoint A) (l : LatticeLink X ι) :
    (gaugeGenerator e W lam l : A) = (lam l.site : A) -
      unitaryConj (W l) (lam (l.site + e l.dir)) :=
  rfl

/-- **The linearised transport of a gauge direction telescopes**:
`h_w(∇_W λ) = λ(x) - Ad(W(w)) λ(end w)`. -/
theorem pathHolonomyDeriv_gaugeGenerator (lam : X → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) :
    pathHolonomyDeriv W e (gaugeGenerator e W lam) x w =
      (lam x : A) - unitaryConj (pathHolonomy e W x w) (lam (pathEnd e x w)) := by
  induction w generalizing x with
  | nil =>
    simp [pathHolonomyDeriv, pathHolonomy_nil, pathEnd_nil, unitaryConj_apply]
  | cons s w ih =>
    rw [pathHolonomyDeriv, ih, pathHolonomy_cons, pathEnd_cons, unitaryConj_mul_apply, map_sub]
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTransportDeriv, stepTransport, stepTarget, Bool.false_eq_true, ↓reduceIte,
        coe_gaugeGenerator, sub_add_cancel, map_sub, neg_sub]
      rw [unitaryConj_inv_unitaryConj]
      abel
    · simp only [stepTransportDeriv, stepTransport, stepTarget, ↓reduceIte, coe_gaugeGenerator]
      abel

end Gauge

section Average

variable [AddCommGroup X] [Fintype ι] [LinearOrder ι] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- **The linearised block average of a gauge direction**: with the closed loops `loop t` at `y`
and the straight path `c` of `L` steps along `μ`,
`q(∇_W λ) = λ(y) - Ad(W(c)) λ(y + L e_μ) + ∑ₜ wₜ (λ(y) - Ad(W(loop t)) λ(y))`. -/
theorem linearisedBlockAverage_gaugeGenerator (lam : X → selfAdjoint A) (L : ℕ) (y : X)
    (μ : ι) :
    linearisedBlockAverage e W L y μ (gaugeGenerator e W lam) =
      ((lam y : A) - unitaryConj (pathHolonomy e W y (List.replicate L (μ, true)))
          (lam (y + L • e μ))) +
        ∑ t ∈ loopIndex L, loopWeight L t •
          ((lam y : A) - unitaryConj (pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2))
            (lam y)) := by
  rw [linearisedBlockAverage, add_comm, pathHolonomyDeriv_gaugeGenerator, pathEnd_replicate]
  congr 1
  refine sum_congr rfl fun t ht ↦ ?_
  obtain ⟨-, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  rw [pathHolonomyDeriv_gaugeGenerator, pathEnd_blockLoopWord hΓ hΓ']

/-- **On gauge directions the linearised block average is the coarse gauge direction of the
restriction to the base points, up to the loops**:
`‖q(∇_W λ) - (λ(y) - Ad(W(c)) λ(y + L e_μ))‖ ≤ 2 ((d + 1) L)² a₀ ‖λ(y)‖` when the plaquettes of
`W` are within `a₀` of `1`. -/
theorem norm_linearisedBlockAverage_gaugeGenerator_sub_le {L : ℕ} (hL : 0 < L)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hW : ∀ p : LatticePlaquette X ι, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ a₀)
    (lam : X → selfAdjoint A) (y : X) (μ : ι) :
    ‖linearisedBlockAverage e W L y μ (gaugeGenerator e W lam) -
        ((lam y : A) - unitaryConj (pathHolonomy e W y (List.replicate L (μ, true)))
          (lam (y + L • e μ)))‖ ≤
      2 * (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀ * ‖(lam y : A)‖ := by
  rw [linearisedBlockAverage_gaugeGenerator, add_sub_cancel_left]
  set C₁ : ℝ := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 with hC₁
  have hterm (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) (ht : t ∈ loopIndex L) :
      ‖loopWeight L t • ((lam y : A) - unitaryConj
          (pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2)) (lam y))‖ ≤
        loopWeight L t * (2 * C₁ * a₀ * ‖(lam y : A)‖) := by
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    have hloop := norm_pathHolonomy_blockLoopWord_sub_one_le (L := L) (μ := μ) hW ha₀ hΓ hΓ' y
    have hlen : ((t.2.1.length + L : ℕ) : ℝ) ≤ ((Fintype.card ι + 1) * L : ℕ) := by
      have := length_le_of_mem_contourFamily hn hΓ
      exact_mod_cast (by nlinarith : t.2.1.length + L ≤ (Fintype.card ι + 1) * L)
    have hloop' : ‖((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
        C₁ * a₀ := by
      refine hloop.trans ?_
      rw [hC₁]
      gcongr
      exact_mod_cast hlen
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (loopWeight_pos hL t), ← norm_neg, neg_sub]
    refine mul_le_mul_of_nonneg_left ?_ (loopWeight_pos hL t).le
    refine (norm_unitaryConj_sub_le _ _).trans ?_
    have h0 : 0 ≤ ‖(lam y : A)‖ := norm_nonneg _
    nlinarith
  calc ‖∑ t ∈ loopIndex L, loopWeight L t • ((lam y : A) - unitaryConj
          (pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2)) (lam y))‖
      ≤ ∑ t ∈ loopIndex L, loopWeight L t * (2 * C₁ * a₀ * ‖(lam y : A)‖) :=
        (norm_sum_le _ _).trans (sum_le_sum hterm)
    _ = 2 * C₁ * a₀ * ‖(lam y : A)‖ := by rw [← sum_mul, sum_loopWeight hL, one_mul]

/-- **The linearised block average is bounded**: `‖q(Y)‖ ≤ (2 d + 3) L sup ‖Y‖`. -/
theorem norm_linearisedBlockAverage_le {L : ℕ} (hL : 0 < L)
    (Y : LatticeLink X ι → selfAdjoint A) {η : ℝ} (hY : ∀ l, ‖Y l‖ ≤ η) (y : X) (μ : ι) :
    ‖linearisedBlockAverage e W L y μ Y‖ ≤ ((2 * Fintype.card ι + 3) * L : ℕ) * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hY ⟨y, μ⟩)
  have hterm (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) (ht : t ∈ loopIndex L) :
      ‖loopWeight L t • pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2)‖ ≤
        loopWeight L t * (((2 * (Fintype.card ι + 1)) * L : ℕ) * η) := by
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (loopWeight_pos hL t)]
    refine mul_le_mul_of_nonneg_left ((norm_pathHolonomyDeriv_le W e Y hY y _).trans ?_)
      (loopWeight_pos hL t).le
    refine mul_le_mul_of_nonneg_right ?_ hη
    have h₁ := length_le_of_mem_contourFamily hn hΓ
    have h₂ := length_le_of_mem_contourFamily hn hΓ'
    rw [length_blockLoopWord]
    exact_mod_cast (by nlinarith :
      t.2.1.length + L + t.2.2.length + L ≤ 2 * (Fintype.card ι + 1) * L)
  have hsum : ‖∑ t ∈ loopIndex L, loopWeight L t •
      pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2)‖ ≤
        (((2 * (Fintype.card ι + 1)) * L : ℕ) * η) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq ?_)
    rw [← sum_mul, sum_loopWeight hL, one_mul]
  have hc := norm_pathHolonomyDeriv_le W e Y hY y (List.replicate L (μ, true))
  rw [List.length_replicate] at hc
  rw [linearisedBlockAverage]
  refine (norm_add_le _ _).trans ?_
  have e1 : (((2 * Fintype.card ι + 3) * L : ℕ) : ℝ) * η =
      (((2 * (Fintype.card ι + 1)) * L : ℕ) : ℝ) * η + L * η := by
    push_cast
    ring
  rw [e1]
  exact add_le_add hsum hc

end Average

end LatticeGauge
