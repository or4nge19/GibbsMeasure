/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerGlue
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.LandauDefect

/-!
# The gauge-fixed coercivity at the small-field backgrounds

The covariant principal coercivity (harvest O-1 = N1.1; rs21 (9.3) at a general background; the
principal part of T. Bałaban, CMP 99 (1985), 389, (3.26)) at every background `U` whose
plaquettes of level `j` are within `(L²)^{K-j} B` of `1`, `B L^{2K} ≤ κ₀`, in the curl form: the
energy is `∑_p τ (C_p(x)²)`, the square of the covariant curl at `U`, which along the gauge
directions is the commutator with the curvature, not zero (Nielsen–Olesen: the Hessian of the
Wilson action is not positive on the charged modes at a nonflat background, so the constraint
term `‖Q^B x‖²` and the Landau term are kept).

* `coe_gaugeDirection_eq_sub_unitaryConj`, `covPathSum_gaugeDirection`: **the covariant transport
  of a gauge direction telescopes**, `h^W_w(D(W) ω) = ω(x) - Ad(W(w)) ω(x_w)` along every word
  (staged here; home `CovariantStep`, which imports both `covPathSum` and `gaugeDirection`);
* `covariantCurlC_gaugeDirection`, `norm_covariantCurlC_gaugeDirection_le`: **the covariant curl
  of a gauge direction is the commutator with the plaquette holonomy**,
  `C_p(D(W) ω) = ω(x_p) - Ad(W_p) ω(x_p)`, of norm at most `2 ‖W_p - 1‖ ‖ω(x_p)‖`;
* `trace_covariantCurlC_sub_mul_le`, `sum_trace_covariantCurlC_gaugeDirection_le`: the curl
  energy is a quadratic form, and along the gauge directions it is at most
  `4 d² ‖τ‖ (∑_a ‖b_a‖²) B² |ω|²` (the defect);
* `exists_forall_le_gaugeFixed_of_levelPlaquette`: **the covariant principal coercivity at the
  small-field backgrounds** (O-1 = N1.1),
  `m⁻² ‖x‖² ≤ K' (∑_p τ (C_p(x)²) + ‖R Xᵀ x‖² + m^{d-4} ‖Q^B x‖²)`, `R` the orthogonal projection
  onto the Laplacians of `ker Q'_{K-k}(U)` (`Matrix.exists_projection_laplacian`), from the
  distance estimate (6.5) at `U` by `Matrix.inv_sq_mul_dotProduct_le_of_defect`.
* `exists_forall_le_backgroundHessian_of_plaquette`: **the coercivity of the operator (3.26)
  itself** of the uniform geometry, `Δ(U)` the Hessian of the action ((3.10)–(3.12),
  `backgroundHessian`): the curvature correction `Δ′(U)` (rs17 (43.7),
  `abs_backgroundHessian_sub_sum_covariantCurlC_le_sum_sq`) is absorbed for `α₀` small, rs17
  (44.8) (`hessian_absorb_arith`). The source's constants are existential (CMP 99b Thm 3.1/3.3:
  "positive constants … dependent on d and L only"; Thm 3.11; CMP 96 p. 246 `γ₀`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### The covariant curl of a gauge direction -/

section GaugeDirection

variable {X : Type*} [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)
  (ω : X → selfAdjoint A)

/-- The gauge direction on a link as an element of `A`: `ω(x) - Ad(W(l)) ω(x′)`. -/
theorem coe_gaugeDirection_eq_sub_unitaryConj (l : LatticeLink X ι) :
    (gaugeDirection e W ω l : A) = (ω l.site : A) - unitaryConj (W l) (ω (l.target e) : A) := by
  rw [coe_gaugeDirection_apply, unitaryConj_apply]

/-- **The covariant transport of a gauge direction telescopes**: along every word `w` from `x`,
`h^W_w(D(W) ω) = ω(x) - Ad(W(w)) ω(x_w)`, `W(w)` the transport and `x_w` the end of the path. -/
theorem covPathSum_gaugeDirection (x : X) (w : List (ι × Bool)) :
    covPathSum e W (fun l ↦ (gaugeDirection e W ω l : A)) x w =
      (ω x : A) - unitaryConj (pathHolonomy e W x w) (ω (pathEnd e x w) : A) := by
  induction w generalizing x with
  | nil =>
    simp only [covPathSum_nil, pathHolonomy, pathEnd, List.foldl_nil, unitaryConj_apply,
      OneMemClass.coe_one, one_mul, star_one, mul_one, sub_self]
  | cons s w ih =>
    rw [covPathSum_cons, ih, covStepGen_unitary, pathHolonomy_cons, pathEnd_cons,
      unitaryConj_mul_apply, map_sub]
    obtain ⟨μ, _ | _⟩ := s
    · simp only [Bool.false_eq_true, ↓reduceIte, stepTransport, stepTarget]
      rw [coe_gaugeDirection_eq_sub_unitaryConj, map_sub, unitaryConj_inv_unitaryConj]
      have ht : (⟨x - e μ, μ⟩ : LatticeLink X ι).target e = x := by
        simp [LatticeLink.target]
      rw [ht]
      abel
    · simp only [↓reduceIte, stepTransport, stepTarget]
      rw [coe_gaugeDirection_eq_sub_unitaryConj]
      have ht : (⟨x, μ⟩ : LatticeLink X ι).target e = x + e μ := rfl
      rw [ht]
      abel

variable [LinearOrder ι]

/-- **The covariant curl of a gauge direction is the commutator with the plaquette holonomy**:
`C_p(D(W) ω) = ω(x_p) - Ad(W_p) ω(x_p)`, `x_p` the site of the plaquette. -/
theorem covariantCurlC_gaugeDirection (p : LatticePlaquette X ι) :
    covariantCurlC e W (fun l ↦ (gaugeDirection e W ω l : A)) p =
      (ω p.site : A) - unitaryConj (plaquetteHolonomy e W p) (ω p.site : A) := by
  rw [covariantCurlC, covPathSum_gaugeDirection, plaquetteHolonomy_eq_pathHolonomy, plaquetteWord,
    pathEnd_square]

/-- **The covariant curl of a gauge direction is at most the curvature**:
`‖C_p(D(W) ω)‖ ≤ 2 ‖W_p - 1‖ ‖ω(x_p)‖`. -/
theorem norm_covariantCurlC_gaugeDirection_le (p : LatticePlaquette X ι) :
    ‖covariantCurlC e W (fun l ↦ (gaugeDirection e W ω l : A)) p‖ ≤
      2 * ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ * ‖(ω p.site : A)‖ := by
  rw [covariantCurlC_gaugeDirection, norm_sub_rev]
  exact norm_unitaryConj_sub_le _ _

end GaugeDirection

/-! ### The curl energy -/

section Energy

variable [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
/-- **The curl energy is a quadratic form**: `τ (C_p(Y - Y')²) ≤ 2 τ (C_p(Y)²) + 2 τ (C_p(Y')²)`,
from the parallelogram identity and `τ (C_p(Y + Y')²) ≥ 0`. -/
theorem trace_covariantCurlC_sub_mul_le [Finite κ] {τ : A →L[ℝ] ℝ}
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {M : ℕ}
    (W : LatticeLink (ι → ZMod M) ι → unitary A)
    (Y Y' : LatticeLink (ι → ZMod M) ι → selfAdjoint A)
    (p : LatticePlaquette (ι → ZMod M) ι) :
    τ (covariantCurlC (Pi.single · 1) W (fun l ↦ ((Y - Y') l : A)) p *
        covariantCurlC (Pi.single · 1) W (fun l ↦ ((Y - Y') l : A)) p) ≤
      2 * τ (covariantCurlC (Pi.single · 1) W (fun l ↦ (Y l : A)) p *
        covariantCurlC (Pi.single · 1) W (fun l ↦ (Y l : A)) p) +
      2 * τ (covariantCurlC (Pi.single · 1) W (fun l ↦ (Y' l : A)) p *
        covariantCurlC (Pi.single · 1) W (fun l ↦ (Y' l : A)) p) := by
  set P := covariantCurlC (Pi.single · 1) W (fun l ↦ (Y l : A)) p with hP
  set Q := covariantCurlC (Pi.single · 1) W (fun l ↦ (Y' l : A)) p with hQ
  have hlin (h h' : LatticeLink (ι → ZMod M) ι → A) (s : ℂ) :
      covariantCurlC (Pi.single · 1) W (h + s • h') p =
        covariantCurlC (Pi.single · 1) W h p + s • covariantCurlC (Pi.single · 1) W h' p := by
    have := congrFun (map_add (covariantCurlLinear (Pi.single · 1) W) h (s • h')) p
    rw [map_smul] at this
    simpa using this
  have hsub : covariantCurlC (Pi.single · 1) W (fun l ↦ ((Y - Y') l : A)) p = P - Q := by
    have e : (fun l ↦ ((Y - Y') l : A)) =
        (fun l ↦ (Y l : A)) + (-1 : ℂ) • (fun l ↦ (Y' l : A)) := by
      funext l
      simp [sub_eq_add_neg]
    rw [e, hlin, neg_one_smul, ← sub_eq_add_neg]
  have hadd : covariantCurlC (Pi.single · 1) W (fun l ↦ ((Y + Y') l : A)) p = P + Q := by
    have e : (fun l ↦ ((Y + Y') l : A)) =
        (fun l ↦ (Y l : A)) + (1 : ℂ) • (fun l ↦ (Y' l : A)) := by
      funext l
      simp
    rw [e, hlin, one_smul]
  have h0 := trace_covariantCurlC_mul_self_nonneg hb W (Y + Y') p
  rw [hadd] at h0
  rw [hsub]
  have e : (P - Q) * (P - Q) = 2 • (P * P) + 2 • (Q * Q) - (P + Q) * (P + Q) := by noncomm_ring
  rw [e, map_sub, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  linarith

/-- `τ (Z Z) ≤ ‖τ‖ ‖Z‖²`. -/
theorem trace_mul_self_le_norm_sq (τ : A →L[ℝ] ℝ) (Z : A) : τ (Z * Z) ≤ ‖τ‖ * ‖Z‖ ^ 2 :=
  calc τ (Z * Z) ≤ ‖τ (Z * Z)‖ := Real.le_norm_self _
    _ ≤ ‖τ‖ * ‖Z * Z‖ := τ.le_opNorm _
    _ ≤ ‖τ‖ * (‖Z‖ * ‖Z‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖τ‖ * ‖Z‖ ^ 2 := by ring

omit [DecidableEq κ] in
/-- **The curl energy of a gauge direction is at most the curvature**: if the plaquettes of `W`
are within `B` of `1`,
`∑_p τ (C_p(D(W) ω)²) ≤ 4 d² ‖τ‖ (∑_a ‖b_a‖²) B² ∑_x |ω(x)|²` in the coordinates of `b`
(`norm_covariantCurlC_gaugeDirection_le`). -/
theorem sum_trace_covariantCurlC_gaugeDirection_le {τ : A →L[ℝ] ℝ}
    (b : Module.Basis κ ℝ (selfAdjoint A)) {M : ℕ} [NeZero M]
    (W : LatticeLink (ι → ZMod M) ι → unitary A) {B : ℝ}
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ B)
    (ω : (ι → ZMod M) → selfAdjoint A) :
    ∑ p, τ (covariantCurlC (Pi.single · 1) W
        (fun l ↦ (gaugeDirection (Pi.single · 1) W ω l : A)) p *
      covariantCurlC (Pi.single · 1) W (fun l ↦ (gaugeDirection (Pi.single · 1) W ω l : A)) p) ≤
      4 * (Fintype.card ι : ℝ) ^ 2 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * B ^ 2 *
        ∑ x, b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) := by
  have hp (p : LatticePlaquette (ι → ZMod M) ι) : τ (covariantCurlC (Pi.single · 1) W
      (fun l ↦ (gaugeDirection (Pi.single · 1) W ω l : A)) p * covariantCurlC (Pi.single · 1) W
        (fun l ↦ (gaugeDirection (Pi.single · 1) W ω l : A)) p) ≤
      ‖τ‖ * (4 * B ^ 2) * ‖(ω p.site : A)‖ ^ 2 := by
    have h2 := (norm_covariantCurlC_gaugeDirection_le (Pi.single · 1) W ω p).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hW p) (by norm_num))
        (norm_nonneg (ω p.site : A)))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg τ)
    refine (trace_mul_self_le_norm_sq τ _).trans (h4.trans_eq ?_)
    ring
  have hγ (x : ι → ZMod M) : ‖(ω x : A)‖ ^ 2 ≤
      (∑ a, ‖(b a : A)‖ ^ 2) * (b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x)) :=
    norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b (ω x)
  have h5 := sum_latticePlaquette_site_le (ι := ι) (fun x ↦ ‖(ω x : A)‖ ^ 2)
    fun _ ↦ sq_nonneg _
  have h6 : ∑ x, ‖(ω x : A)‖ ^ 2 ≤
      ∑ x, (∑ a, ‖(b a : A)‖ ^ 2) * (b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x)) :=
    sum_le_sum fun x _ ↦ hγ x
  have hc : 0 ≤ ‖τ‖ * (4 * B ^ 2) := by positivity
  calc _ ≤ ∑ p : LatticePlaquette (ι → ZMod M) ι, ‖τ‖ * (4 * B ^ 2) * ‖(ω p.site : A)‖ ^ 2 :=
        sum_le_sum fun p _ ↦ hp p
    _ = ‖τ‖ * (4 * B ^ 2) * ∑ p : LatticePlaquette (ι → ZMod M) ι, ‖(ω p.site : A)‖ ^ 2 := by
        rw [mul_sum]
    _ ≤ ‖τ‖ * (4 * B ^ 2) * ((Fintype.card ι : ℝ) ^ 2 *
          ∑ x, (∑ a, ‖(b a : A)‖ ^ 2) * (b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x))) :=
        mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h6 (by positivity))) hc
    _ = _ := by rw [← mul_sum]; ring

end Energy

/-! ### The gauge-fixed coercivity at a small-field background -/

section Coercivity

variable [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {L : ℕ} [NeZero L]

/-- **The covariant principal coercivity at the small-field backgrounds** (harvest O-1 = N1.1;
rs21 (9.3) at a general background, in the curl form; the principal part of T. Bałaban,
CMP 99 (1985), 389, (3.26)): for `L ≥ 2`, `F = contourFamily` (the contours of the source) and a
basis `b` orthonormal for a cyclic `τ`, there are `κ₀ > 0` and `K' > 0`, depending on `d`, `L`,
`τ`, `b` only, such that for the volumes `2 ((2 d + 3) L + 1) ≤ L N`, every `U` whose plaquettes
of every level `j ≤ K` are within `(L²)^{K-j} B` of `1` with `B L^{2K} ≤ κ₀`, and every `k ≤ K`,
`m = L^k`, the orthogonal projection `R` onto the Laplacians `XᵀX μ` of the gauge functions with
`Q'_{K-k}(U) μ = 0` satisfies
`m⁻² ‖x‖² ≤ K' (∑_p τ (C_p(x)²) + ‖R Xᵀ x‖² + m^{d-4} ‖Q^B x‖²)` for every `x`, `C_p` the
covariant curl at `U`, `X` the matrix of the gauge directions and `Q^B` the matrix of the
block-sum average of level `K - k`. The distance estimate (6.5) at `U`
(`exists_dist_of_levelPlaquette`), the Poincaré inequality on `ker Q'`
(`exists_dotProduct_le_of_toMatrix_towerGaugeAverage_mulVec_eq_zero_of_levelPlaquette`), the
right inverse (`exists_matrix_rightInverse_towerGaugeAverage_of_levelPlaquette`), (L2)
(`exists_towerBlockSumAverage_gaugeDirection`) and the curvature defect
(`sum_trace_covariantCurlC_gaugeDirection_le`) in `Matrix.inv_sq_mul_dotProduct_le_of_defect`;
no bound on `XᵀX J` (which needs a Landau frame) is used. -/
theorem exists_forall_le_gaugeFixed_of_levelPlaquette (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ K' > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (B : ℝ), 0 ≤ B →
      (∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
          ((L : ℝ) ^ 2) ^ (K - j) * B) →
      B * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k ≤ K,
      ∀ X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      X = Matrix.of (fun r g ↦ (levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) U (Pi.single g.1 (b g.2))) r) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage contourFamily U (K - k)) →
      ∃ R : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
        (∀ μ, towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
          R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ)) ∧
        (∀ f, ∃ μ, towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 ∧
          Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f) ∧
        (∀ v, (∀ μ, towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
          v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0) ∧
        ∀ x, (((L : ℝ) ^ k) ^ 2)⁻¹ * (x ⬝ᵥ x) ≤
          K' * (∑ p, τ (covariantCurlC (Pi.single · 1) U
              (fun l ↦ ((levelBasis b K).equivFun.symm x l : A)) p *
            covariantCurlC (Pi.single · 1) U
              (fun l ↦ ((levelBasis b K).equivFun.symm x l : A)) p) +
            (R *ᵥ (Xᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Xᵀ *ᵥ x)) +
            ((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) * ((QB *ᵥ x) ⬝ᵥ (QB *ᵥ x))) := by
  classical
  obtain ⟨κd, hκd, Cd, hCd, Cε, Hd⟩ := exists_dist_of_levelPlaquette (ι := ι) hL hτ hb
  obtain ⟨κ₂, hκ₂, J₀, J₁, HJ⟩ :=
    exists_matrix_rightInverse_towerGaugeAverage_of_levelPlaquette (A := A) hL hb
      (isContourChoice_contourFamily (ι := ι))
  obtain ⟨κP, hκP, HP⟩ :=
    exists_dotProduct_le_of_toMatrix_towerGaugeAverage_mulVec_eq_zero_of_levelPlaquette (A := A)
      hL hτ hb (isContourChoice_contourFamily (ι := ι))
  obtain ⟨r₅, hr₅, H₅⟩ := exists_towerBlockSumAverage_gaugeDirection (ι := ι) (A := A) (L := L)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = ∑ a, ‖(b a : A)‖ ^ 2 := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Fintype.card ι := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 * Real.sqrt d := ⟨_, rfl⟩
  have hP2 : P ^ 2 = 4 * d := by rw [hP, mul_pow, Real.sq_sqrt hd0]; ring
  obtain ⟨m', hm'⟩ : ∃ m' : ℝ, m' = (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hm'0 : 0 ≤ m' := by rw [hm']; positivity
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 8 * Cd * (4 * d ^ 2 * ‖τ‖ * γ) * P ^ 4 * (1 + J₁ ^ 2) +
      Cd * Cε ^ 2 + 1 := ⟨_, rfl⟩
  have hZ1 : 1 ≤ Z := by
    have : 0 ≤ 8 * Cd * (4 * d ^ 2 * ‖τ‖ * γ) * P ^ 4 * (1 + J₁ ^ 2) + Cd * Cε ^ 2 := by
      have := hCd.le
      positivity
    rw [hZ]
    linarith
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = 2 * P ^ 2 + (1 + 2 * P ^ 2 * J₁ ^ 2) * (8 * Cd + 1) :=
    ⟨_, rfl⟩
  have hK'0 : 0 < K' := by
    have h1 : 0 < 8 * Cd + 1 := by linarith
    have h2 : 0 < 1 + 2 * P ^ 2 * J₁ ^ 2 := by positivity
    rw [hK']
    nlinarith [sq_nonneg P, mul_pos h2 h1]
  refine ⟨min (min κd κ₂) (min κP (min (r₅ / (m' + 1) / 2) (1 / (2 * Z)))),
    lt_min (lt_min hκd hκ₂) (lt_min hκP (lt_min (by positivity) (by positivity))), K', hK'0,
    fun N K _ hN U B hB0 hpl hκ k hk X hX QB hQB ↦ ?_⟩
  have hκd' := hκ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ₂' := hκ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκP' := hκ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκl' := hκ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hκZ := hκ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hN' : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := le_trans (by nlinarith) hN
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  -- the plaquettes
  have hfine : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ B :=
    fun p ↦ by
      have h := hpl K le_rfl p
      rwa [levelFieldN_self, Nat.sub_self, pow_zero, one_mul] at h
  have hplK : ∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
        B * ((L : ℝ) ^ K) ^ 2 := fun j hj p ↦ by
    refine (hpl j hj p).trans ?_
    have e : ((L : ℝ) ^ 2) ^ (K - j) = ((L : ℝ) ^ (K - j)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ hL1 (Nat.sub_le K j)) 2) hB0
  have hloops : TowerLoopsNear A L N K r₅ U := by
    refine towerLoopsNear_of_plaquettes U (by positivity) ?_ hplK
    have h2 : r₅ / (m' + 1) / 2 < r₅ / (m' + 1) := half_lt_self (by positivity)
    rw [← hm']
    linarith
  -- the scale
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (L : ℝ) ^ k := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hmK : m ^ 2 ≤ ((L : ℝ) ^ K) ^ 2 := by
    rw [hm]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hL1 hk) 2
  have hβ : B * m ^ 2 ≤ 1 / (2 * Z) := (mul_le_mul_of_nonneg_left hmK hB0).trans hκZ
  have hβ0 : 0 ≤ B * m ^ 2 := by positivity
  have hZ0 : Z ≠ 0 := (lt_of_lt_of_le one_pos hZ1).ne'
  have hZβ : Z * (B * m ^ 2) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hβ (by linarith : (0 : ℝ) ≤ Z)
    rwa [show Z * (1 / (2 * Z)) = 1 / 2 by field_simp] at this
  have hβ1 : B * m ^ 2 ≤ 1 := by
    have : Z * (B * m ^ 2) ≥ B * m ^ 2 := le_mul_of_one_le_left hβ0 hZ1
    linarith
  have hZβ2 : Z * (B * m ^ 2) ^ 2 ≤ 1 / 2 := by
    have : (B * m ^ 2) ^ 2 ≤ B * m ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ Z)
    linarith
  -- the average `T = m^{d/2} P'`
  obtain ⟨ad, had⟩ : ∃ ad : ℝ, ad = ((L : ℝ) ^ Fintype.card ι) ^ k := ⟨_, rfl⟩
  have ha0 : 0 < ad := by rw [had]; positivity
  have hsa : Real.sqrt ad ≠ 0 := (Real.sqrt_pos.2 ha0).ne'
  obtain ⟨P', hP'⟩ : ∃ P', P' = LinearMap.toMatrix (levelSiteBasis (L := L) (N := N) b K)
      (levelSiteBasis (L := L) (N := N) b (K - k)) (towerGaugeAverage contourFamily U (K - k)) :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Real.sqrt ad • P' := ⟨_, rfl⟩
  have hTP (f : (ι → ZMod (towerSize L N K)) × κ → ℝ) : T *ᵥ f = 0 ↔
      towerGaugeAverage contourFamily U (K - k) (fun y ↦ ∑ a, f (y, a) • b a) = 0 := by
    rw [hT, smul_mulVec, smul_eq_zero, or_iff_right hsa, hP', toMatrix_mulVec_eq_equivFun,
      levelSiteBasis_equivFun_symm_apply, LinearEquiv.map_eq_zero_iff]
  have hTle (f : (ι → ZMod (towerSize L N K)) × κ → ℝ) : (T *ᵥ f) ⬝ᵥ (T *ᵥ f) ≤ f ⬝ᵥ f := by
    rw [hT, smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt ha0.le, had, hP']
    exact toMatrix_towerGaugeAverage_mulVec_dotProduct_le hτ hb
      (isContourChoice_contourFamily (ι := ι)) U hk f
  -- the right inverse and the Poincaré inequality at `U`
  obtain ⟨J, hTJ, -, hDJ⟩ := HJ N K hN' U B hB0 hpl hκ₂' k hk
  rw [← had, ← hP', ← hT] at hTJ
  rw [← hX, ← hm] at hDJ
  have hPc (f : (ι → ZMod (towerSize L N K)) × κ → ℝ) (hf : T *ᵥ f = 0) :
      f ⬝ᵥ f ≤ (P * m) ^ 2 * ((X *ᵥ f) ⬝ᵥ (X *ᵥ f)) := by
    have hf' : P' *ᵥ f = 0 := by
      rw [hT, smul_mulVec, smul_eq_zero, or_iff_right hsa] at hf
      exact hf
    rw [hP'] at hf'
    have := HP N K hN' U B hB0 hpl hκP' k hk f hf'
    rw [← hX, ← hm] at this
    refine this.trans_eq ?_
    rw [mul_pow, hP2, hd]
  -- the Landau projection
  obtain ⟨R, -, hRN, hsol, hkill⟩ :=
    Matrix.exists_projection_laplacian X (LinearMap.ker (Matrix.toLin' T))
  have hker (μ : (ι → ZMod (towerSize L N K)) × κ → ℝ) :
      μ ∈ LinearMap.ker (Matrix.toLin' T) ↔ T *ᵥ μ = 0 := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
  have hRN' (μ) (hμ : T *ᵥ μ = 0) : R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ) :=
    hRN μ ((hker μ).2 hμ)
  have hkill' (v) (hv : ∀ μ, T *ᵥ μ = 0 → v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) : R *ᵥ v = 0 :=
    hkill v fun μ hμ ↦ hv μ ((hker μ).1 hμ)
  -- the energies
  have hc0 (a : levelCoordIndex ι κ L N K → ℝ) : 0 ≤ ∑ p, τ (covariantCurlC (Pi.single · 1) U
      (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p * covariantCurlC (Pi.single · 1) U
        (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p) :=
    sum_nonneg fun p _ ↦ trace_covariantCurlC_mul_self_nonneg hb U _ p
  have hcsub (a a' : levelCoordIndex ι κ L N K → ℝ) :
      ∑ p, τ (covariantCurlC (Pi.single · 1) U
        (fun l ↦ ((levelBasis b K).equivFun.symm (a - a') l : A)) p *
        covariantCurlC (Pi.single · 1) U
          (fun l ↦ ((levelBasis b K).equivFun.symm (a - a') l : A)) p) ≤
      2 * ∑ p, τ (covariantCurlC (Pi.single · 1) U
        (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p *
        covariantCurlC (Pi.single · 1) U (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p) +
      2 * ∑ p, τ (covariantCurlC (Pi.single · 1) U
        (fun l ↦ ((levelBasis b K).equivFun.symm a' l : A)) p *
        covariantCurlC (Pi.single · 1) U
          (fun l ↦ ((levelBasis b K).equivFun.symm a' l : A)) p) := by
    rw [map_sub, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun p _ ↦ trace_covariantCurlC_sub_mul_le hb U _ _ p
  have hcD (ν : (ι → ZMod (towerSize L N K)) × κ → ℝ) :
      ∑ p, τ (covariantCurlC (Pi.single · 1) U
        (fun l ↦ ((levelBasis b K).equivFun.symm (X *ᵥ ν) l : A)) p *
        covariantCurlC (Pi.single · 1) U
          (fun l ↦ ((levelBasis b K).equivFun.symm (X *ᵥ ν) l : A)) p) ≤
      (4 * d ^ 2 * ‖τ‖ * γ * B ^ 2) * (ν ⬝ᵥ ν) := by
    rw [hX, of_repr_gaugeDirection_mulVec, LinearEquiv.symm_apply_apply]
    refine (sum_trace_covariantCurlC_gaugeDirection_le b U hfine _).trans (le_of_eq ?_)
    rw [← dotProduct_levelSiteBasis_equivFun, LinearEquiv.apply_symm_apply, hd, hγ]
  have hqD (a : levelCoordIndex ι κ L N K → ℝ) (ν : (ι → ZMod (towerSize L N K)) × κ → ℝ)
      (hν : T *ᵥ ν = 0) : ad / m ^ 2 * ((QB *ᵥ (a - X *ᵥ ν)) ⬝ᵥ (QB *ᵥ (a - X *ᵥ ν))) =
        ad / m ^ 2 * ((QB *ᵥ a) ⬝ᵥ (QB *ᵥ a)) := by
    have hν' := (hTP ν).1 hν
    have hQX : QB *ᵥ (X *ᵥ ν) = 0 := by
      rw [hX, of_repr_gaugeDirection_mulVec, levelSiteBasis_equivFun_symm_apply, hQB,
        toMatrix_mulVec_eq_equivFun, LinearEquiv.symm_apply_apply,
        (H₅ N K U hloops (isContourChoice_contourFamily (ι := ι)) (Nat.sub_le K k) _).1, hν',
        map_zero, map_zero]
    rw [mulVec_sub, hQX, sub_zero]
  -- the distance estimate with its `ε` term absorbed
  have hdist (a : levelCoordIndex ι κ L N K → ℝ) : ∃ ν, T *ᵥ ν = 0 ∧
      (a - X *ᵥ ν) ⬝ᵥ (a - X *ᵥ ν) ≤ Cd * (m ^ 2 * ∑ p, τ (covariantCurlC (Pi.single · 1) U
        (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p * covariantCurlC (Pi.single · 1) U
          (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p) +
        ad / m ^ 2 * ((QB *ᵥ a) ⬝ᵥ (QB *ᵥ a))) + (a ⬝ᵥ a) / 2 := by
    obtain ⟨ν, hν, hle⟩ := Hd N K hN U B hB0 hpl hκd' k hk X hX QB hQB a
    refine ⟨ν, (hTP ν).2 hν, hle.trans ?_⟩
    rw [← hm, ← had]
    have hε : Cd * (Cε * (B * m ^ 2)) ^ 2 ≤ 1 / 2 := by
      have h1 : Cd * Cε ^ 2 ≤ Z := by
        rw [hZ]
        have : 0 ≤ 8 * Cd * (4 * d ^ 2 * ‖τ‖ * γ) * P ^ 4 * (1 + J₁ ^ 2) := by
          have := hCd.le
          positivity
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (B * m ^ 2))
      calc Cd * (Cε * (B * m ^ 2)) ^ 2 = Cd * Cε ^ 2 * (B * m ^ 2) ^ 2 := by ring
        _ ≤ Z * (B * m ^ 2) ^ 2 := h2
        _ ≤ 1 / 2 := hZβ2
    have ha := dotProduct_self_nonneg a
    have := mul_le_mul_of_nonneg_right hε ha
    linarith
  -- the smallness of the defect
  have hsmall : 8 * Cd * (4 * d ^ 2 * ‖τ‖ * γ * B ^ 2) * P ^ 4 * (1 + J₁ ^ 2) * m ^ 4 ≤ 1 / 2 := by
    have h1 : 8 * Cd * (4 * d ^ 2 * ‖τ‖ * γ) * P ^ 4 * (1 + J₁ ^ 2) ≤ Z := by
      rw [hZ]
      have : 0 ≤ Cd * Cε ^ 2 := by
        have := hCd.le
        positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (B * m ^ 2))
    calc 8 * Cd * (4 * d ^ 2 * ‖τ‖ * γ * B ^ 2) * P ^ 4 * (1 + J₁ ^ 2) * m ^ 4 =
        8 * Cd * (4 * d ^ 2 * ‖τ‖ * γ) * P ^ 4 * (1 + J₁ ^ 2) * (B * m ^ 2) ^ 2 := by ring
      _ ≤ Z * (B * m ^ 2) ^ 2 := h2
      _ ≤ 1 / 2 := hZβ2
  refine ⟨R, fun μ hμ ↦ hRN' μ ((hTP μ).2 hμ), fun f ↦ ?_,
    fun v hv ↦ hkill' v fun μ hμ ↦ hv μ ((hTP μ).1 hμ), fun x ↦ ?_⟩
  · obtain ⟨μ, hμ, e⟩ := hsol f
    exact ⟨μ, (hTP μ).1 ((hker μ).1 hμ), e⟩
  · have H := Matrix.inv_sq_mul_dotProduct_le_of_defect X T J R
      (fun a ↦ ∑ p, τ (covariantCurlC (Pi.single · 1) U
        (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p * covariantCurlC (Pi.single · 1) U
          (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p))
      (fun a ↦ ad / m ^ 2 * ((QB *ᵥ a) ⬝ᵥ (QB *ᵥ a))) hm0 hCd.le (by positivity) hTJ hTle hDJ
      hPc hRN' hkill' hc0 hcsub hcD (fun a ↦ mul_nonneg (by positivity) (dotProduct_self_nonneg _))
      hqD hdist hsmall x
    rw [← hK'] at H
    rw [← hm]
    refine H.trans_eq ?_
    have hm0' : m ≠ 0 := hm0.ne'
    have hw : m ^ ((Fintype.card ι : ℤ) - 4) = ad / (m ^ 2) ^ 2 := by
      rw [zpow_sub₀ hm0', zpow_natCast, show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast,
        had, hm]
      ring
    rw [hw]
    ring

/-- **The covariant principal coercivity at the small-field backgrounds, from the fine
plaquettes** (harvest O-1 = N1.1 in the consumer form: the principal part of T. Bałaban,
CMP 99 (1985), 389, (3.26), at every background with `‖U_p - 1‖ ≤ α₀ η²`, `η = L^{-K}`): there
are `κ₀ > 0` and `K' > 0`, depending on `d`, `L`, `τ`, `b` only, such that for the volumes
`2 ((2 d + 3) L + 1) ≤ L N`, every `U` whose fine plaquettes are within `α₀ η²` of `1` with
`α₀ ≤ κ₀`, and every `k ≤ K`, the conclusion of `exists_forall_le_gaugeFixed_of_levelPlaquette`
holds: Proposition 2 of CMP 98 along the tower
(`norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul`) puts the plaquettes of level `j`
within `(L²)^{K-j} (2 α₀ η²)` of `1`. -/
theorem exists_forall_le_gaugeFixed_of_plaquette (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ K' > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α₀ : ℝ), 0 ≤ α₀ →
      α₀ ≤ κ₀ → (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) → ∀ k ≤ K,
      ∀ X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      X = Matrix.of (fun r g ↦ (levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) U (Pi.single g.1 (b g.2))) r) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage contourFamily U (K - k)) →
      ∃ R : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
        (∀ μ, towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
          R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ)) ∧
        (∀ f, ∃ μ, towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 ∧
          Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f) ∧
        (∀ v, (∀ μ, towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
          v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0) ∧
        ∀ x, (((L : ℝ) ^ k) ^ 2)⁻¹ * (x ⬝ᵥ x) ≤
          K' * (∑ p, τ (covariantCurlC (Pi.single · 1) U
              (fun l ↦ ((levelBasis b K).equivFun.symm x l : A)) p *
            covariantCurlC (Pi.single · 1) U
              (fun l ↦ ((levelBasis b K).equivFun.symm x l : A)) p) +
            (R *ᵥ (Xᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Xᵀ *ᵥ x)) +
            ((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) * ((QB *ᵥ x) ⬝ᵥ (QB *ᵥ x))) := by
  obtain ⟨κ₁, hκ₁, K', hK', H⟩ := exists_forall_le_gaugeFixed_of_levelPlaquette (ι := ι) hL hτ hb
  set c₀ : ℝ := 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  refine ⟨min (κ₁ / 2) (1 / (3 * c₀)), lt_min (by positivity) (by positivity), K', hK',
    fun N K _ hN U α₀ hα₀ hκ hU k hk X hX QB hQB ↦ ?_⟩
  have hκ432 : c₀ * α₀ ≤ 1 / 3 := by
    have h := hκ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hLK : ((L : ℝ) ^ K) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  refine H N K hN U (2 * α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) (by positivity) (fun j hj p ↦ ?_) ?_ k hk X
    hX QB hQB
  · refine (norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hN hα₀ hκ432 hU hj p).trans
      (le_of_eq ?_)
    have e : ((L : ℝ) ^ 2) ^ (K - j) = ((L : ℝ) ^ (K - j)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e]
    ring
  · have e : 2 * α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2 * ((L : ℝ) ^ K) ^ 2 = 2 * α₀ := by
      field_simp
    rw [e]
    linarith [hκ.trans (min_le_left _ _)]

/-- The absorption of the curvature correction of the Hessian: from `M Z ≤ K' (S + R + Q)`,
`|H - S| ≤ 2 t δ c W`, `W ≤ γ Z`, `δ ≤ α M` and `K' (1 + a⁻¹) (2 t c γ α) ≤ 1/2`,
`M Z ≤ 2 K' (1 + a⁻¹) (H + R + a Q)`. -/
theorem hessian_absorb_arith {M Z S H R Q W t δ c γ α a K' : ℝ} (hK' : 0 < K') (ha : 0 < a)
    (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hS : 0 ≤ S) (hR : 0 ≤ R) (hQ : 0 ≤ Q) (ht : 0 ≤ t)
    (hc : 0 ≤ c) (hδ0 : 0 ≤ δ) (hW0 : 0 ≤ W)
    (hx : M * Z ≤ K' * (S + R + Q)) (hH : |H - S| ≤ 2 * t * δ * c * W) (hW : W ≤ γ * Z)
    (hδ : δ ≤ α * M) (habs : K' * (1 + a⁻¹) * (2 * t * c * γ * α) ≤ 1 / 2) :
    M * Z ≤ 2 * K' * (1 + a⁻¹) * (H + R + a * Q) := by
  have hk : 0 ≤ K' * (1 + a⁻¹) := by positivity
  have h1 : S + R + Q ≤ (1 + a⁻¹) * (S + R + a * Q) := by
    have e : (1 + a⁻¹) * (S + R + a * Q) = S + R + Q + (a⁻¹ * (S + R) + a * Q) := by
      field_simp
      ring
    have h0 : 0 ≤ a⁻¹ * (S + R) + a * Q := by positivity
    linarith
  have hE : 2 * t * δ * c * W ≤ 2 * t * c * γ * α * (M * Z) := by
    have h2 : 2 * t * δ * c * W ≤ 2 * t * (α * M) * c * (γ * Z) := by
      have hαM : 0 ≤ α * M := hδ0.trans hδ
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (by positivity))
        hc) hW hW0 (by positivity)
    linarith [h2]
  have hcurl : S ≤ H + 2 * t * c * γ * α * (M * Z) := by
    have := neg_le_of_abs_le hH
    linarith
  have e2 : K' * (1 + a⁻¹) * (2 * t * c * γ * α) * (M * Z) ≤ 1 / 2 * (M * Z) :=
    mul_le_mul_of_nonneg_right habs (mul_nonneg hM hZ)
  have h3 : M * Z ≤ K' * (1 + a⁻¹) * (S + R + a * Q) := by
    refine hx.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hK'.le
  have h4 : K' * (1 + a⁻¹) * (S + R + a * Q) ≤
      K' * (1 + a⁻¹) * (H + R + a * Q) + K' * (1 + a⁻¹) * (2 * t * c * γ * α) * (M * Z) := by
    have := mul_le_mul_of_nonneg_left hcurl hk
    nlinarith [this]
  linarith

/-- **The coercivity of the operator of CMP 99b at a small-field background** (T. Bałaban,
CMP 99 (1985), 389, (3.26) of the uniform geometry, `Δ_a(U) = Δ(U) + D R D* + Q* a Q`, with
`Δ(U)` the Hessian of the action, (3.10)–(3.12): `backgroundHessian`; rs17 (44.8)): for `L ≥ 2`,
a basis `b` orthonormal for a cyclic `τ` and `a > 0`, there are `κ₀ > 0` and `K₀ > 0`, depending
on `d`, `L`, `τ`, `b`, `a` only, such that for the volumes `2 ((2 d + 3) L + 1) ≤ L N`, every `U`
whose plaquettes are within `α₀ η²` of `1` with `α₀ ≤ κ₀`, `η = L^{-K}`, and every `k ≤ K`, the
orthogonal projection `R` of `exists_forall_le_gaugeFixed_of_plaquette` satisfies
`m⁻² ‖x‖² ≤ K₀ (H_U(x) + ‖R Xᵀ x‖² + a m^{d-4} ‖Q^B x‖²)`, `m = L^k`: the curvature correction
`Δ′(U)` (`abs_backgroundHessian_sub_sum_covariantCurlC_le_sum_sq`) is absorbed in the
principal coercivity. -/
theorem exists_forall_le_backgroundHessian_of_plaquette (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {a : ℝ} (ha : 0 < a) :
    ∃ κ₀ > 0, ∃ K₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α₀ : ℝ), 0 ≤ α₀ →
      α₀ ≤ κ₀ → (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) → ∀ k ≤ K,
      ∀ X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      X = Matrix.of (fun r g ↦ (levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) U (Pi.single g.1 (b g.2))) r) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage contourFamily U (K - k)) →
      ∃ R : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
        (∀ μ, towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
          R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ)) ∧
        (∀ f, ∃ μ, towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 ∧
          Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f) ∧
        (∀ v, (∀ μ, towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
          v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0) ∧
        ∀ x, (((L : ℝ) ^ k) ^ 2)⁻¹ * (x ⬝ᵥ x) ≤
          K₀ * (backgroundHessian (Pi.single · 1) U τ univ ((levelBasis b K).equivFun.symm x) +
            (R *ᵥ (Xᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Xᵀ *ᵥ x)) +
            a * (((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) * ((QB *ᵥ x) ⬝ᵥ (QB *ᵥ x)))) := by
  obtain ⟨κ₁, hκ₁, K', hK', H⟩ := exists_forall_le_gaugeFixed_of_plaquette (ι := ι) hL hτ hb
  have hγ0 : 0 ≤ ∑ a, ‖(b a : A)‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc0 : (0 : ℝ) ≤ 16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1)) := by
    positivity
  have hcH : 0 ≤ K' * (1 + a⁻¹) * (2 * ‖τ‖ * (16 * (Fintype.card ι * Fintype.card ι *
      (Fintype.card ι + 1))) * (∑ a, ‖(b a : A)‖ ^ 2)) := by positivity
  refine ⟨min κ₁ (1 / (2 * (K' * (1 + a⁻¹) * (2 * ‖τ‖ * (16 * (Fintype.card ι *
      Fintype.card ι * (Fintype.card ι + 1))) * (∑ a, ‖(b a : A)‖ ^ 2))) + 1)),
    lt_min hκ₁ (by positivity), 2 * K' * (1 + a⁻¹), by positivity,
    fun N K _ hN U α₀ hα₀ hκ hU k hk X hX QB hQB ↦ ?_⟩
  obtain ⟨R, h1, h2, h3, hx⟩ := H N K hN U α₀ hα₀ (hκ.trans (min_le_left _ _)) hU k hk X hX QB
    hQB
  refine ⟨R, h1, h2, h3, fun x ↦ ?_⟩
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hδ0 : 0 ≤ α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2 := by positivity
  have hHS := abs_backgroundHessian_sub_sum_covariantCurlC_le_sum_sq hδ0 hU τ hτ
    ((levelBasis b K).equivFun.symm x)
  have hW := sum_norm_sq_levelBasis_equivFun_symm_le b x
  have hm : (((L : ℝ) ^ K)⁻¹) ^ 2 ≤ (((L : ℝ) ^ k) ^ 2)⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ hLR hk) 2)
  have hδ : α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2 ≤ α₀ * (((L : ℝ) ^ k) ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_left hm hα₀
  have hS := sum_nonneg fun p (_ : p ∈ (univ : Finset (LatticePlaquette
    (ι → ZMod (towerSize L N K)) ι))) ↦ trace_covariantCurlC_mul_self_nonneg hb U
      ((levelBasis b K).equivFun.symm x) p
  have hQ : 0 ≤ ((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) * ((QB *ᵥ x) ⬝ᵥ (QB *ᵥ x)) :=
    mul_nonneg (zpow_nonneg (by positivity) _) (dotProduct_self_nonneg _)
  have habs : K' * (1 + a⁻¹) * (2 * ‖τ‖ * (16 * (Fintype.card ι * Fintype.card ι *
      (Fintype.card ι + 1))) * (∑ a, ‖(b a : A)‖ ^ 2) * α₀) ≤ 1 / 2 := by
    have hκ2 := hκ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at hκ2
    nlinarith [hκ2]
  exact hessian_absorb_arith hK' ha (by positivity) (dotProduct_self_nonneg x) hS
    (dotProduct_self_nonneg _) hQ (norm_nonneg τ) hc0 hδ0 (sum_nonneg fun _ _ ↦ sq_nonneg _) (hx x)
    hHS hW hδ habs

end Coercivity


end LatticeGauge
