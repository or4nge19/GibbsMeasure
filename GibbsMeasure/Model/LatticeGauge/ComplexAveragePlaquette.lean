/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTransport
public import GibbsMeasure.Model.LatticeGauge.CurlNorm

/-!
# The plaquettes of the complexified block average (holomorphic CMP 98 Proposition 1)

T. Bałaban, CMP 98 (1985), 17, Proposition 1 bounds the plaquettes of the block average of a
field with small plaquettes: the coarse plaquette is within `L² δ + C₀ (L² δ)²` of `1` if the fine
plaquettes are within `δ` (`norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near` for
unitary fields). Proposition 4 needs it for the complexified fields `exp (i Z)`, `Z` complex,
on which the analytic double-contour average (0.4) `coarseLogC` acts. This file proves it there.

**Why plaquettes, not a norm.** Along the tower the gauge-invariant plaquettes are propagated, not
the linear curl of the curl-aware norm (`CurlNorm.lean`): for the nonlinear average, the
commutators of the coarse links contribute to the coarse linear curl terms of order `‖Z‖²` with no
small factor, while the coarse plaquette holonomy is bounded by `L²` times the fine plaquettes up
to terms quadratic in the plaquettes. The curl-aware norm controls the input field and the linear
operators.

**The proof** (Bałaban's, for complexified fields):
* in the axial gauge from the centre of the block (`baseAxial`, frames in `G^c`), the links within
  `R` of the centre are within `R K^{2R + 13} δ` of `1` (`norm_baseAxial_units_sub_one_le`),
  `K = e^ρ` bounding the norms of `exp (± i Z)`;
* the analytic average is covariant under complex gauge transformations
  (`blockAverageC_eq_of_gauge`, with the local logarithm commuting with conjugation,
  `exists_localLog_conj`), and the frame at the centre is `1`, so the coarse plaquette is the
  one of the axial field;
* for the small axial field the coarse plaquette is `1 + i curl (Q Z)` up to a Cauchy remainder
  quadratic in its supremum (`exists_norm_coarsePlaquetteC_sub_le`), `Q = linearAverageC`;
* `curl (Q Z)` is the block average of the curls over the `L × L` squares (`curlC_linearAverageC`),
  at most `L²` times the largest fine curl, which is the fine plaquette up to a quadratic term.
-/

@[expose] public section

open Complex Filter Topology NormedSpace Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### The local logarithm commutes with conjugation, quantitatively -/

section LocalLog

variable (A) in
/-- **The local logarithm commutes with conjugation**, on a ball of radius independent of the
conjugating unit: there are `ρ > 0` and `C ≥ 0` such that if `‖a - 1‖ < ρ` then
`exp (log a) = a` and `‖log a‖ ≤ C ‖a - 1‖`, and if moreover `‖u‖ ‖u⁻¹‖ ‖a - 1‖ < ρ`, then
`log (u a u⁻¹) = u (log a) u⁻¹`. -/
theorem exists_localLog_conj : ∃ ρ > 0, ∃ C ≥ 0, ∀ a : A, ‖a - 1‖ < ρ →
    exp (localLog ℂ A a) = a ∧ ‖localLog ℂ A a‖ ≤ C * ‖a - 1‖ ∧
    ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨ρL, hρL, -, hL⟩ := exists_ball_localLog A
  obtain ⟨ρe, hρe, he⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  set ρ := min (ρL / 2) (ρL * ρe / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρL' : ρ ≤ ρL / 2 := min_le_left _ _
  have hρe' : ρ ≤ ρL * ρe / 2 := min_le_right _ _
  refine ⟨ρ, hρ0, 2 / ρL, by positivity, fun a ha ↦ ?_⟩
  have haL : ‖a - 1‖ < ρL := ha.trans_le (hρL'.trans (by linarith))
  obtain ⟨hexp, hlog⟩ := hL a haL
  refine ⟨hexp, hlog, fun u hu ↦ ?_⟩
  have hconj : ‖(u : A) * localLog ℂ A a * ((u⁻¹ : Aˣ) : A)‖ < ρe := by
    calc ‖(u : A) * localLog ℂ A a * ((u⁻¹ : Aˣ) : A)‖
        ≤ ‖(u : A)‖ * ‖localLog ℂ A a‖ * ‖((u⁻¹ : Aˣ) : A)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖(u : A)‖ * (2 / ρL * ‖a - 1‖) * ‖((u⁻¹ : Aˣ) : A)‖ := by gcongr
      _ = 2 / ρL * (‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖) := by ring
      _ < 2 / ρL * ρ := mul_lt_mul_of_pos_left hu (by positivity)
      _ ≤ 2 / ρL * (ρL * ρe / 2) := mul_le_mul_of_nonneg_left hρe' (by positivity)
      _ = ρe := by field_simp
  have h₁ : (u : A) * a * ((u⁻¹ : Aˣ) : A) =
      exp ((u : A) * localLog ℂ A a * ((u⁻¹ : Aˣ) : A)) := by
    rw [exp_units_conj, hexp]
  rw [h₁]
  exact he _ (mem_ball_zero_iff.2 hconj)

end LocalLog

/-! ### Covariance of the analytic average under complex gauge transformations -/

section Covariance

variable [Fintype ι] [LinearOrder ι] {X : Type*} [AddCommGroup X] {e : ι → X}

/-- **The analytic double-contour average is covariant under complex gauge transformations**: if
on every link read by the average from `y` along `μ` the field `exp (i W′)` is the gauge transform
by `u` of `exp (i W)`, and the loops of `exp (i W)` are within `ρ` of `1` also after conjugation by
`u(y)` (`ρ` of `exists_localLog_conj`), then the average of `W′` is `u(y)` times the average of `W`
times `u(y + L e_μ)⁻¹`. -/
theorem blockAverageC_eq_of_gauge {ρ : ℝ}
    (hρ : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (L : ℕ) (W W' : LatticeLink X ι → A) (u : X → Aˣ) (y : X) (μ : ι)
    (hread : ∀ l, (∃ t ∈ loopIndex (ι := ι) L, l ∈ pathLinks e y (blockLoopWord L μ t.2.1 t.2.2)) ∨
        l ∈ pathLinks e y (List.replicate L (μ, true)) →
      expField W' l = u l.site * expField W l * (u (LatticeLink.target e l))⁻¹)
    (hloop : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy e (expField W) y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ ∧
      ‖((u y : Aˣ) : A)‖ * ‖(((u y)⁻¹ : Aˣ) : A)‖ *
        ‖((pathHolonomy e (expField W) y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ) :
    blockAverageC e L W' y μ =
      (u y : A) * blockAverageC e L W y μ * (((u (y + L • e μ))⁻¹ : Aˣ) : A) := by
  have hcongr (w : List (ι × Bool)) (hw : ∀ l ∈ pathLinks e y w,
      expField W' l = u l.site * expField W l * (u (LatticeLink.target e l))⁻¹) :
      pathHolonomy e (expField W') y w = u y * pathHolonomy e (expField W) y w *
        (u (pathEnd e y w))⁻¹ := by
    have h : pathHolonomy e (expField W') y w = pathHolonomy e
        (gaugeTransform LatticeLink.site (LatticeLink.target e) u (expField W)) y w :=
      pathHolonomy_congr fun l hl ↦ hw l hl
    rw [h, pathHolonomy_gaugeTransform]
  have hS := hcongr (List.replicate L (μ, true)) fun l hl ↦ hread l (Or.inr hl)
  rw [pathEnd_replicate] at hS
  have hY : averageLogC e L W' y μ =
      (u y : A) * averageLogC e L W y μ * (((u y)⁻¹ : Aˣ) : A) := by
    unfold averageLogC
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    have h := hcongr (blockLoopWord L μ t.2.1 t.2.2) fun l hl ↦ hread l (Or.inl ⟨t, ht, hl⟩)
    rw [pathEnd_blockLoopWord hΓ hΓ'] at h
    rw [h, Units.val_mul, Units.val_mul, hρ _ (hloop t ht).1 (u y) (hloop t ht).2,
      mul_smul_comm, smul_mul_assoc]
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  unfold blockAverageC
  rw [hY, exp_units_conj, hS, Units.val_mul, Units.val_mul]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

end Covariance

/-! ### Plaquettes and curls of exponential fields -/

section Plaquette

variable [LinearOrder ι] {X : Type*} [AddCommGroup X] (e : ι → X)

/-- `‖exp x‖ ≤ e^{‖x‖}`. -/
theorem norm_exp_le_exp_norm' (x : A) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  have h₁ := NormedSpace.norm_exp_sub_one_le x
  have h₂ := norm_one_le_one (A := A)
  calc ‖exp x‖ = ‖(exp x - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖exp x - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
    _ ≤ Real.exp ‖x‖ := by linarith

/-- **The plaquette of an exponential field** is the product of the four exponentials. -/
theorem coe_plaquetteHolonomy_expField (W : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    ((plaquetteHolonomy e (expField W) p : Aˣ) : A) =
      exp (I • W ⟨p.site, p.dir1⟩) * exp (I • W ⟨p.site + e p.dir1, p.dir2⟩) *
        exp (-(I • W ⟨p.site + e p.dir2, p.dir1⟩)) * exp (-(I • W ⟨p.site, p.dir2⟩)) := by
  simp only [plaquetteHolonomy, squareHolonomy, Units.val_mul, coe_expField, coe_expField_inv]

/-- **The curl is the plaquette of the exponential field to first order** (CMP 98 (49), for
complexified fields): `‖curl Z(p)‖ ≤ ‖exp (i Z)(∂p) - 1‖ + ¾ (4 r)²` if `‖Z‖ ≤ r ≤ 1/4` on the
links of `p`. -/
theorem norm_curlC_le_of_expField (Z : LatticeLink X ι → A) (p : LatticePlaquette X ι) {r : ℝ}
    (hZ : ∀ l ∈ pathLinks e p.site (plaquetteWord p), ‖Z l‖ ≤ r) (hr : 4 * r ≤ 1) :
    ‖curlC e Z p‖ ≤ ‖((plaquetteHolonomy e (expField Z) p : Aˣ) : A) - 1‖ +
      3 / 4 * (4 * r) ^ 2 := by
  set G := pathGens e Z p.site (plaquetteWord p)
  have hP : ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) = (G.map NormedSpace.exp).prod := by
    rw [plaquetteHolonomy_eq_pathHolonomy]
    have h := coe_pathHolonomy_expField_smul e Z 1 p.site (plaquetteWord p)
    rw [one_smul] at h
    rw [h, List.expProd]
    simp only [one_smul]
    rfl
  have hσ := sum_norm_pathGens_le e Z p.site (plaquetteWord p) hZ
  have hlen : ((plaquetteWord p).length : ℝ) = 4 := by simp [plaquetteWord]
  rw [hlen] at hσ
  have hσ0 : 0 ≤ (G.map (‖·‖)).sum := List.sum_nonneg (by simp)
  have hq := NormedSpace.norm_prod_exp_sub_one_sub_sum_le G
  have hq' := real_exp_sub_one_sub_le hσ0 (hσ.trans hr)
  have hsq := pow_le_pow_left₀ hσ0 hσ 2
  have hcurl : ‖curlC e Z p‖ = ‖G.sum‖ := by
    rw [curlC, norm_neg, norm_smul, Complex.norm_I, one_mul]
  rw [hcurl, hP]
  have e₁ : G.sum = (G.map NormedSpace.exp).prod - 1 -
      ((G.map NormedSpace.exp).prod - 1 - G.sum) := by abel
  rw [e₁]
  refine (norm_sub_le _ _).trans ?_
  linarith

end Plaquette

/-! ### The coarse plaquette of a small field, to first order -/

section Linear

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The curl of the linear average is at most `L²` times the curls of the squares** (from the
identity (48), `curlC_linearAverageC`): the weights of the `L × L` squares are `L^{-d}` per site
of the block. -/
theorem norm_curlC_linearAverageC_le_of_forall (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
    (z : ι → ZMod N) {μ ν : ι} (h : μ < ν) {β : ℝ}
    (hβ : ∀ n ∈ blockOffsets L, ∀ s ∈ Finset.range L, ∀ t ∈ Finset.range L,
      ‖curlC (Pi.single · 1) Z
        ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 +
          t • Pi.single ν 1, μ, ν, h⟩‖ ≤ β) :
    ‖curlC (Pi.single · 1) (linearAverageC L N Z) ⟨z, μ, ν, h⟩‖ ≤ L ^ 2 * β := by
  rw [curlC_linearAverageC]
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast NeZero.pos L) _
  calc ‖∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ s ∈ Finset.range L,
        ∑ t ∈ Finset.range L, curlC (Pi.single · 1) Z
          ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 +
            t • Pi.single ν 1, μ, ν, h⟩‖
      ≤ ∑ _n ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L * (L * β)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hLd)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hLd).le
        refine (norm_sum_le _ _).trans ?_
        calc ∑ s ∈ Finset.range L, ‖∑ t ∈ Finset.range L, curlC (Pi.single · 1) Z
              ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 +
                t • Pi.single ν 1, μ, ν, h⟩‖
            ≤ ∑ _s ∈ Finset.range L, ∑ _t ∈ Finset.range L, β :=
              Finset.sum_le_sum fun s hs ↦ (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun t ht ↦ hβ n hn s hs t ht)
          _ = L * (L * β) := by simp
    _ = L ^ 2 * β := by
        rw [Finset.sum_const, card_blockOffsets, nsmul_eq_mul]
        push_cast
        field_simp

end Linear

/-! ### The coarse plaquette of a small field: Cauchy remainder -/

section Cauchy

variable [Fintype ι] [LinearOrder ι]

/-- The derivative at `t = 0` of `exp (± i a(t))` along a curve with `a(0) = 0`. -/
theorem hasDerivAt_exp_smul_of_zero {a : ℝ → A} {a' : A} (ha : HasDerivAt a a' 0) (ha0 : a 0 = 0)
    (c : ℂ) : HasDerivAt (fun t ↦ exp (c • a t)) (c • a') 0 := by
  have h₁ : HasDerivAt (fun t ↦ c • a t) (c • a') 0 := ha.const_smul c
  have h₂ : HasFDerivAt (exp : A → A) ((1 : A →L[ℂ] A).restrictScalars ℝ) (c • a 0) := by
    rw [ha0, smul_zero]
    exact (hasFDerivAt_exp_zero (𝕂 := ℂ)).restrictScalars ℝ
  exact (h₂.comp_hasDerivAt (0 : ℝ) h₁).congr_deriv (by simp)

variable (A) in
/-- **The coarse plaquette of a small field is `1 + i curl (Q Z)` to second order**, uniformly in
the volume: there are `r > 0` and `C ≥ 0`, depending on `d`, `L` and `A` only, such that on every
torus, for every coarse plaquette `P` and every field with `‖Z‖ ≤ r` (supremum norm),
`‖exp (i M(Z))(∂P) - 1 - i curl (Q Z)(P)‖ ≤ C ‖Z‖²`, `M(Z) = coarseLogC L N Z` the analytic
average and `Q = linearAverageC` its linearisation. The proof is the Cauchy estimate for the
second-order remainder of the analytic map `Z ↦ exp (i M(Z))(∂P) - 1`, bounded by `e⁴ + 1` on
the ball of `exists_ball_coarseLogC`. -/
theorem exists_norm_coarsePlaquetteC_sub_le (L : ℕ) [NeZero L] :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N] (P : LatticePlaquette (ι → ZMod N) ι)
      (Z : LatticeLink (ι → ZMod (L * N)) ι → A), ‖Z‖ ≤ r →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (coarseLogC L N Z)) P : Aˣ) : A) - 1 -
          I • curlC (Pi.single · 1) (linearAverageC L N Z) P‖ ≤ C * ‖Z‖ ^ 2 := by
  obtain ⟨R, hR, hball⟩ := exists_ball_coarseLogC (ι := ι) (A := A) L
  set M : ℝ := Real.exp 1 ^ 4 + 1 with hMdef
  refine ⟨R / 4, by positivity, 8 * M / R ^ 2, by positivity, fun N _ P Z hZ ↦ ?_⟩
  set c₁ : LatticeLink (ι → ZMod N) ι := ⟨P.site, P.dir1⟩
  set c₂ : LatticeLink (ι → ZMod N) ι := ⟨P.site + Pi.single P.dir1 1, P.dir2⟩
  set c₃ : LatticeLink (ι → ZMod N) ι := ⟨P.site + Pi.single P.dir2 1, P.dir1⟩
  set c₄ : LatticeLink (ι → ZMod N) ι := ⟨P.site, P.dir2⟩
  set a : LatticeLink (ι → ZMod N) ι → (LatticeLink (ι → ZMod (L * N)) ι → A) → A :=
    fun c W ↦ coarseLogC L N W c
  set f : (LatticeLink (ι → ZMod (L * N)) ι → A) → A := fun W ↦
    exp (I • a c₁ W) * exp (I • a c₂ W) * exp (-(I • a c₃ W)) * exp (-(I • a c₄ W)) - 1
  have hf : ∀ W, ((plaquetteHolonomy (Pi.single · 1) (expField (coarseLogC L N W)) P : Aˣ) :
      A) - 1 = f W := fun W ↦ by
    rw [coe_plaquetteHolonomy_expField]
  have hexpan (c : LatticeLink (ι → ZMod N) ι) (s : ℂ) (W) (hW : W ∈ ball (0 : _) R) :
      AnalyticAt ℂ (fun W ↦ exp (s • a c W)) W :=
    AnalyticAt.comp (f := fun W ↦ s • a c W) (exp_analytic (𝕂 := ℂ) _)
      (((hball N c).1 W hW).const_smul (c := s))
  have han : AnalyticOnNhd ℂ f (ball 0 R) := fun W hW ↦ by
    have h₃ : AnalyticAt ℂ (fun W ↦ exp (-(I • a c₃ W))) W := by
      simpa [neg_smul] using hexpan c₃ (-I) W hW
    have h₄ : AnalyticAt ℂ (fun W ↦ exp (-(I • a c₄ W))) W := by
      simpa [neg_smul] using hexpan c₄ (-I) W hW
    exact ((((hexpan c₁ I W hW).mul (hexpan c₂ I W hW)).mul h₃).mul h₄).sub analyticAt_const
  have hM : ∀ W ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R, ‖f W‖ ≤ M := by
    intro W hW
    have hb (c : LatticeLink (ι → ZMod N) ι) (s : ℂ) (hs : ‖s‖ = 1) :
        ‖exp (s • a c W)‖ ≤ Real.exp 1 := by
      refine (norm_exp_le_exp_norm' _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_smul, hs, one_mul]
      exact (hball N c).2 W hW
    have h₃ : ‖exp (-(I • a c₃ W))‖ ≤ Real.exp 1 := by
      simpa [neg_smul] using hb c₃ (-I) (by simp)
    have h₄ : ‖exp (-(I • a c₄ W))‖ ≤ Real.exp 1 := by
      simpa [neg_smul] using hb c₄ (-I) (by simp)
    have h₁ := hb c₁ I (by simp)
    have h₂ := hb c₂ I (by simp)
    have he := Real.exp_pos 1
    calc ‖f W‖ ≤ ‖exp (I • a c₁ W) * exp (I • a c₂ W) * exp (-(I • a c₃ W)) *
          exp (-(I • a c₄ W))‖ + ‖(1 : A)‖ := norm_sub_le _ _
      _ ≤ ‖exp (I • a c₁ W)‖ * ‖exp (I • a c₂ W)‖ * ‖exp (-(I • a c₃ W))‖ *
          ‖exp (-(I • a c₄ W))‖ + 1 := by
          gcongr
          · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))) (norm_nonneg _))
          · exact norm_one_le_one
      _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 + 1 := by gcongr
      _ = M := by rw [hMdef]; ring
  have hf0 : f 0 = 0 := by simp [f, a]
  -- the derivative at `0`
  have hd : fderiv ℂ f 0 Z = I • curlC (Pi.single · 1) (linearAverageC L N Z) P := by
    have hdiff : DifferentiableAt ℂ f 0 := (han 0 (mem_ball_self hR)).differentiableAt
    refine fderiv_apply_eq_of_hasDerivAt_real_line hdiff ?_
    have hline (c : LatticeLink (ι → ZMod N) ι) (s : ℂ) :
        HasDerivAt (fun t : ℝ ↦ exp (s • a c (0 + t • Z))) (s • linearAverageC L N Z c) 0 := by
      have h := hasDerivAt_pi.1 (hasDerivAt_coarseLogC_smul_zero (A := A) (L := L) (N := N) Z) c
      refine hasDerivAt_exp_smul_of_zero (a := fun t : ℝ ↦ a c (0 + t • Z)) ?_ ?_ s
      · simpa [a] using h
      · simp [a]
    have h₁ := hline c₁ I
    have h₂ := hline c₂ I
    have h₃ := hline c₃ (-I)
    have h₄ := hline c₄ (-I)
    have hp := (((h₁.fun_mul h₂).fun_mul h₃).fun_mul h₄).sub_const (1 : A)
    have hval (c : LatticeLink (ι → ZMod N) ι) (s : ℂ) : exp (s • a c (0 + (0 : ℝ) • Z)) = 1 := by
      simp [a]
    simp only [hval, one_mul, mul_one] at hp
    convert hp using 1
    · funext t
      simp [f, neg_smul]
    · rw [curlC_eq_sub]
      simp only [smul_add, smul_sub, neg_smul]
      abel
  have h := norm_sub_sub_fderiv_zero_le hR han hM (ρ := ‖Z‖) hZ le_rfl
    (by rw [norm_zero]; exact norm_nonneg Z) (y := 0)
  rw [sub_zero, hf0, sub_zero, hd, ← hf] at h
  refine h.trans (le_of_eq ?_)
  ring

end Cauchy

end LatticeGauge
