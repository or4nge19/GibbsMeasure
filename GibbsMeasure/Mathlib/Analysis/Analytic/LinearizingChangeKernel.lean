/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChangeHigher
public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedHessian
public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredKernelOf

/-!
# Kernel decay of the linearising change in base-point weighted norms

The linearising change `D = C(B - h D)` (`GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChange`)
on fields over two finite index sets: fine fields `F → V` (the variables `B`) and coarse fields
`𝔅 → V` (the values of `C` and `D`), each index placed at a position of a space `P` with a
distance `dP` (nonnegative, symmetric, with the triangle inequality: in the application the
hierarchy distance of the multiscale geometry, in which the blocks of every level have bounded
diameter). For a base point `p₀` and a rate `ρ ≥ 0`, the **base-point weighted vector**
`x ↦ e^{ρ dP(pos x, p₀)} X x` (`baseWeighted`) measures decay away from `p₀` in the supremum
norm. Two kinds of operators act boundedly on these norms with constants independent of the
index sets:

* a **local averaging** `T` (the derivative of the nonlinear averages),
  `‖T v c‖ ≤ γ ∑_b q c b ‖v b‖` with weights `q c b ≥ 0` of total mass at most `1` supported
  within `r` of `c` (`norm_baseWeighted_le_of_average`, cost `γ e^{ρ r}`);
* a **decaying kernel** `h` (Bałaban's operator `H`): `‖h X b‖ ≤ B₀ ∑_c e^{-δ₀ dP(b, c)} ‖X c‖`
  with multiscale sums `∑_c e^{-(δ₀ - ρ) dP(b, c)} ≤ S` (`norm_baseWeighted_le_of_decay`, cost
  `B₀ S`).

**Theorem** (`norm_baseWeighted_fderiv_linearizingChange_le`, the research note RS6 (4.8) in the
marked-source norm, `linearizingMap_fderiv_decay`). If `C′(B′)` is a local averaging and `h` a
decaying kernel with `γ e^{ρ r} B₀ S ≤ 1/2`, then `‖D′(B) X‖_{p₀} ≤ 2 γ e^{ρ r} ‖X‖_{p₀}` for
every base point. For one marked fine input `X = δ_b u` the bound keeps the weight of the
average (`norm_fderiv_linearizingChange_single_apply_le`):
`‖D′(B) (δ_b u) (c)‖ ≤ 2 γ e^{ρ r} (sup_{c'} q c' b) e^{-ρ dP(c, b)} ‖u‖`, Bałaban's CMP 102b
(73) with `sup q ≈ L^{-j d}` the weight of a fine bond in a block average of level `j`.

**The second derivative** (`norm_baseWeighted_fderiv_fderiv_linearizingChange_le`,
`linearizingMap_fderiv2_decay`): from the identity `D″XW + C′hD″XW = C″(P′X)(P′W)`
(`fderiv_fderiv_linearizingChange_apply`), if `C″(B′)` is a local averaging in its first slot
(`‖C″ v w c‖ ≤ γ₂ (∑_b q c b ‖v b‖) ‖w‖`), then with `X` marked and `W` contracted against a field
bounded in the supremum norm, `‖D″XW‖_{p₀} ≤ 2 γ₂ e^{ρ r} p₁ p₁' ‖X‖_{p₀} ‖W‖`,
`p₁ = 1 + 2 B₀ S γ e^{ρ r}` (`P′` in the weighted norm) and `p₁' = 1 + ‖h‖ ‖D′‖` (`P′` in the
supremum norm).

**The third derivative** (`norm_baseWeighted_fderiv_fderiv_fderiv_linearizingChange_le`): from
`fderiv_fderiv_fderiv_linearizingChange_apply`, if moreover `C″` is symmetric and `C‴(B′)` is a
local averaging in its first slot, then with `Z` marked and `X`, `W` in the supremum norm,
`‖D‴ZXW‖_{p₀} ≤ 2 (T₁ + 2 T₂ + T₃) ‖Z‖_{p₀} ‖X‖ ‖W‖` with constants built from those of `D′`, `D″`.

**The three-index kernel of the second derivative**
(`measuredMul_one_add_measuredKernelOf₂_fderiv_fderiv_linearizingChange` and its transposed form):
with `K = K(C′(B′) h)` and `P′ = 1 - h D′(B)`, `(𝟙 + K) ⋆ K(D″) = K(C″) ⋆ (K(P′) ⊗ K(P′))`
(`Matrix.measuredKernelOf₂`). In the two-marked-leg contraction norm of `Matrix.IsContractBounded`
(research note rs103 (6.3)), `K` two-sided bounded by `q < 1` and `K(P′)` by `b_P`, `b_Q` give
`D₂ = (1 - q)⁻¹ b_P d₂ b_Q` from the bound `d₂` of `K(C″ᵀ)`
(`isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange`; rs103 (6.5)). From
the two-sided bounds `c`, `b` of `C′(B′)`, `h` alone (`c b < 1`, `q = c b`,
`b_P = b_Q = 1 + b d₁`, `d₁ = (1 - c b)⁻¹ c`): `D₂ = (1 - c b)⁻¹ (1 + b d₁)² d₂`
(`isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange_of_le`, rs103 (4.4)).
The remainder tensor `t₃ = D″(x) - C″(0)` at a flat point is bounded by the supremum along the
segment of the contraction bounds of `K((D‴(s x) x)ᵀ)`
(`isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange_sub`, the mean value
inequality `Matrix.IsContractBounded.sub_of_hasDerivAt`; rs103 (4.5)). The kernel of `D‴(B) Z`
solves the third-order equation (rs103 (4.3),
`measuredMul_one_add_measuredKernelOf₂_flip_fderiv_fderiv_fderiv_linearizingChange`), which
reduces its contraction bound to those of `C‴(B′)(P′Z)`, `C″(B′)`, `D″(B)` and the two-sided
bounds of `h D″(B) Z` and `C″(B′)(P′Z) h`
(`isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_fderiv_linearizingChange`); the last two
are input-contracted tensor bounds, owed.

The constants depend only on `γ, γ₂, γ₃, B₀, S, r, ρ` (and `‖h‖ ‖D′‖`, `‖h‖ ‖D″‖` for the
unmarked inputs): in the multiscale geometry they are independent of the depth, the volume and
the domains (RS6 §3, §4.2).

## References

* T. Bałaban, CMP 102 (1985), 277, (68)–(73).
-/

@[expose] public section

open Finset Real

section Weighted

variable {ι P V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The base-point weighted vector** `x ↦ e^{ρ dP(pos x, p₀)} X x`. -/
noncomputable def baseWeighted (dP : P → P → ℝ) (pos : ι → P) (ρ : ℝ) (p₀ : P) (X : ι → V) :
    ι → V :=
  fun x ↦ exp (ρ * dP (pos x) p₀) • X x

/-- The base-point weighting as an additive map. -/
noncomputable def baseWeightedHom (dP : P → P → ℝ) (pos : ι → P) (ρ : ℝ) (p₀ : P) :
    (ι → V) →+ (ι → V) where
  toFun := baseWeighted dP pos ρ p₀
  map_zero' := by ext; simp [baseWeighted]
  map_add' X Y := by ext; simp [baseWeighted, smul_add]

theorem baseWeightedHom_apply (dP : P → P → ℝ) (pos : ι → P) (ρ : ℝ) (p₀ : P) (X : ι → V) :
    baseWeightedHom dP pos ρ p₀ X = baseWeighted dP pos ρ p₀ X :=
  rfl

theorem norm_baseWeighted_apply (dP : P → P → ℝ) (pos : ι → P) (ρ : ℝ) (p₀ : P) (X : ι → V)
    (x : ι) : ‖baseWeighted dP pos ρ p₀ X x‖ = exp (ρ * dP (pos x) p₀) * ‖X x‖ := by
  rw [baseWeighted, norm_smul, Real.norm_of_nonneg (exp_pos _).le]

theorem exp_mul_norm_le_norm_baseWeighted [Fintype ι] (dP : P → P → ℝ) (pos : ι → P) (ρ : ℝ)
    (p₀ : P) (X : ι → V) (x : ι) :
    exp (ρ * dP (pos x) p₀) * ‖X x‖ ≤ ‖baseWeighted dP pos ρ p₀ X‖ := by
  rw [← norm_baseWeighted_apply]
  exact norm_le_pi_norm _ x

/-- **Extraction**: a vector with weighted norm at most `K` at the base point `p₀` has
`‖X x‖ ≤ K e^{-ρ dP(pos x, p₀)}`. -/
theorem norm_le_of_norm_baseWeighted_le [Fintype ι] {dP : P → P → ℝ} {pos : ι → P} {ρ : ℝ}
    {p₀ : P} {X : ι → V} {K : ℝ} (h : ‖baseWeighted dP pos ρ p₀ X‖ ≤ K) (x : ι) :
    ‖X x‖ ≤ K * exp (-(ρ * dP (pos x) p₀)) := by
  have h1 := (exp_mul_norm_le_norm_baseWeighted dP pos ρ p₀ X x).trans h
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  exact h1

/-- The weighted norm of a marked input at its own position: `‖δ_b u‖_{pos b} = ‖u‖` when
`dP (pos b) (pos b) = 0`. -/
theorem norm_baseWeighted_single [Fintype ι] [DecidableEq ι] {dP : P → P → ℝ} {pos : ι → P}
    (ρ : ℝ) {b : ι} (hb : dP (pos b) (pos b) = 0) (u : V) :
    ‖baseWeighted dP pos ρ (pos b) (Pi.single b u)‖ = ‖u‖ := by
  have e : baseWeighted dP pos ρ (pos b) (Pi.single b u) = Pi.single b u := by
    ext x
    by_cases hx : x = b
    · subst hx
      simp [baseWeighted, hb]
    · simp [baseWeighted, hx]
  rw [e]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun x ↦ ?_) ?_
  · by_cases hx : x = b
    · subst hx; simp
    · simp [hx]
  · simpa using norm_le_pi_norm (Pi.single b u : ι → V) b

end Weighted

section Operators

variable {F B P V W : Type*} [Fintype F] [Fintype B] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W] {dP : P → P → ℝ} {posF : F → P} {posB : B → P}

/-- **A local averaging is bounded in the base-point weighted norms** (cost `γ e^{ρ r}`): if
`‖T v c‖ ≤ γ ∑_b q c b ‖v b‖` with `q ≥ 0`, `∑_b q c b ≤ 1` and `q c b = 0` unless
`dP(c, b) ≤ r`. -/
theorem norm_baseWeighted_le_of_average (htri : ∀ x y z, dP x z ≤ dP x y + dP y z)
    {ρ γ r : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) {q : B → F → ℝ} (hq0 : ∀ c b, 0 ≤ q c b)
    (hq1 : ∀ c, ∑ b, q c b ≤ 1) (hqr : ∀ c b, q c b ≠ 0 → dP (posB c) (posF b) ≤ r)
    {T : (F → V) → (B → W)} (hT : ∀ v c, ‖T v c‖ ≤ γ * ∑ b, q c b * ‖v b‖) (p₀ : P)
    (v : F → V) :
    ‖baseWeighted dP posB ρ p₀ (T v)‖ ≤
      γ * exp (ρ * r) * ‖baseWeighted dP posF ρ p₀ v‖ := by
  have hK : 0 ≤ γ * exp (ρ * r) * ‖baseWeighted dP posF ρ p₀ v‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hK).2 fun c ↦ ?_
  rw [norm_baseWeighted_apply]
  have hterm : ∀ b, exp (ρ * dP (posB c) p₀) * (q c b * ‖v b‖) ≤
      q c b * (exp (ρ * r) * ‖baseWeighted dP posF ρ p₀ v‖) := fun b ↦ by
    by_cases hq : q c b = 0
    · simp [hq]
    · have hd := hqr c b hq
      have hexp : exp (ρ * dP (posB c) p₀) ≤ exp (ρ * r) * exp (ρ * dP (posF b) p₀) := by
        rw [← exp_add]
        refine exp_le_exp.2 ?_
        have := htri (posB c) (posF b) p₀
        nlinarith
      calc exp (ρ * dP (posB c) p₀) * (q c b * ‖v b‖)
          ≤ exp (ρ * r) * exp (ρ * dP (posF b) p₀) * (q c b * ‖v b‖) := by
            gcongr
            exact mul_nonneg (hq0 c b) (norm_nonneg _)
        _ = q c b * (exp (ρ * r) * (exp (ρ * dP (posF b) p₀) * ‖v b‖)) := by ring
        _ ≤ q c b * (exp (ρ * r) * ‖baseWeighted dP posF ρ p₀ v‖) := by
            gcongr
            · exact hq0 c b
            · exact exp_mul_norm_le_norm_baseWeighted dP posF ρ p₀ v b
  calc exp (ρ * dP (posB c) p₀) * ‖T v c‖
      ≤ exp (ρ * dP (posB c) p₀) * (γ * ∑ b, q c b * ‖v b‖) := by gcongr; exact hT v c
    _ = γ * ∑ b, exp (ρ * dP (posB c) p₀) * (q c b * ‖v b‖) := by
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun b _ ↦ by ring
    _ ≤ γ * ∑ b, q c b * (exp (ρ * r) * ‖baseWeighted dP posF ρ p₀ v‖) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun b _ ↦ hterm b) hγ
    _ = γ * (∑ b, q c b) * (exp (ρ * r) * ‖baseWeighted dP posF ρ p₀ v‖) := by
        rw [← sum_mul]; ring
    _ ≤ γ * 1 * (exp (ρ * r) * ‖baseWeighted dP posF ρ p₀ v‖) := by gcongr; exact hq1 c
    _ = γ * exp (ρ * r) * ‖baseWeighted dP posF ρ p₀ v‖ := by ring

/-- **A decaying kernel is bounded in the base-point weighted norms** (cost `B₀ S`): if
`‖T X b‖ ≤ B₀ ∑_c e^{-δ₀ dP(b, c)} ‖X c‖` and `∑_c e^{-(δ₀ - ρ) dP(b, c)} ≤ S` for every `b`. -/
theorem norm_baseWeighted_le_of_decay (htri : ∀ x y z, dP x z ≤ dP x y + dP y z)
    {ρ δ₀ B₀ S : ℝ} (hρ : 0 ≤ ρ) (hB₀ : 0 ≤ B₀) (hS0 : 0 ≤ S)
    (hS : ∀ b, ∑ c, exp (-((δ₀ - ρ) * dP (posF b) (posB c))) ≤ S)
    {T : (B → V) → (F → W)}
    (hT : ∀ X b, ‖T X b‖ ≤ B₀ * ∑ c, exp (-(δ₀ * dP (posF b) (posB c))) * ‖X c‖) (p₀ : P)
    (X : B → V) :
    ‖baseWeighted dP posF ρ p₀ (T X)‖ ≤ B₀ * S * ‖baseWeighted dP posB ρ p₀ X‖ := by
  have hK : 0 ≤ B₀ * S * ‖baseWeighted dP posB ρ p₀ X‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hK).2 fun b ↦ ?_
  rw [norm_baseWeighted_apply]
  have hterm : ∀ c, exp (ρ * dP (posF b) p₀) * (exp (-(δ₀ * dP (posF b) (posB c))) * ‖X c‖) ≤
      exp (-((δ₀ - ρ) * dP (posF b) (posB c))) * ‖baseWeighted dP posB ρ p₀ X‖ := fun c ↦ by
    have hexp : exp (ρ * dP (posF b) p₀) * exp (-(δ₀ * dP (posF b) (posB c))) ≤
        exp (-((δ₀ - ρ) * dP (posF b) (posB c))) * exp (ρ * dP (posB c) p₀) := by
      rw [← exp_add, ← exp_add]
      refine exp_le_exp.2 ?_
      have := htri (posF b) (posB c) p₀
      nlinarith
    calc exp (ρ * dP (posF b) p₀) * (exp (-(δ₀ * dP (posF b) (posB c))) * ‖X c‖)
        = (exp (ρ * dP (posF b) p₀) * exp (-(δ₀ * dP (posF b) (posB c)))) * ‖X c‖ := by ring
      _ ≤ (exp (-((δ₀ - ρ) * dP (posF b) (posB c))) * exp (ρ * dP (posB c) p₀)) * ‖X c‖ := by
          gcongr
      _ = exp (-((δ₀ - ρ) * dP (posF b) (posB c))) * (exp (ρ * dP (posB c) p₀) * ‖X c‖) := by
          ring
      _ ≤ _ := by
          gcongr
          exact exp_mul_norm_le_norm_baseWeighted dP posB ρ p₀ X c
  calc exp (ρ * dP (posF b) p₀) * ‖T X b‖
      ≤ exp (ρ * dP (posF b) p₀) *
          (B₀ * ∑ c, exp (-(δ₀ * dP (posF b) (posB c))) * ‖X c‖) := by gcongr; exact hT X b
    _ = B₀ * ∑ c, exp (ρ * dP (posF b) p₀) *
          (exp (-(δ₀ * dP (posF b) (posB c))) * ‖X c‖) := by
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun c _ ↦ by ring
    _ ≤ B₀ * ∑ c, exp (-((δ₀ - ρ) * dP (posF b) (posB c))) *
          ‖baseWeighted dP posB ρ p₀ X‖ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun c _ ↦ hterm c) hB₀
    _ = B₀ * (∑ c, exp (-((δ₀ - ρ) * dP (posF b) (posB c)))) *
          ‖baseWeighted dP posB ρ p₀ X‖ := by rw [← sum_mul]; ring
    _ ≤ B₀ * S * ‖baseWeighted dP posB ρ p₀ X‖ := by gcongr; exact hS b

end Operators

section Linearizing

variable {𝕜 F B P V : Type*} [NontriviallyNormedField 𝕜] [Fintype F] [Fintype B]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] {dP : P → P → ℝ} {posF : F → P}
  {posB : B → P} (h : (B → V) →L[𝕜] (F → V)) {C D : (F → V) → (B → V)} {s : Set (F → V)}

/-- **Decay of the derivative of the linearising change** (RS6 (4.8), first member, in the
base-point weighted norms): if `C′(B′)` is a local averaging (cost `γ e^{ρ r}`), `h` a decaying
kernel (cost `B₀ S`) and `γ e^{ρ r} B₀ S ≤ 1/2`, then `‖D′(B) X‖_{p₀} ≤ 2 γ e^{ρ r} ‖X‖_{p₀}` for
every base point `p₀`. -/
theorem norm_baseWeighted_fderiv_linearizingChange_le (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A))) {A : F → V}
    (hA : A ∈ s) (hC : DifferentiableAt 𝕜 C (A - h (D A)))
    (htri : ∀ x y z, dP x z ≤ dP x y + dP y z) {ρ γ r δ₀ B₀ S : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hB₀ : 0 ≤ B₀) (hS0 : 0 ≤ S) {q : B → F → ℝ} (hq0 : ∀ c b, 0 ≤ q c b)
    (hq1 : ∀ c, ∑ b, q c b ≤ 1) (hqr : ∀ c b, q c b ≠ 0 → dP (posB c) (posF b) ≤ r)
    (hC' : ∀ v c, ‖fderiv 𝕜 C (A - h (D A)) v c‖ ≤ γ * ∑ b, q c b * ‖v b‖)
    (hh : ∀ X b, ‖h X b‖ ≤ B₀ * ∑ c, exp (-(δ₀ * dP (posF b) (posB c))) * ‖X c‖)
    (hS : ∀ b, ∑ c, exp (-((δ₀ - ρ) * dP (posF b) (posB c))) ≤ S)
    (hsmall : γ * exp (ρ * r) * (B₀ * S) ≤ 1 / 2) (p₀ : P) (X : F → V) :
    ‖baseWeighted dP posB ρ p₀ (fderiv 𝕜 D A X)‖ ≤
      2 * (γ * exp (ρ * r)) * ‖baseWeighted dP posF ρ p₀ X‖ :=
  norm_map_fderiv_linearizingChange_le h hs hD hfix hA hC (baseWeightedHom dP posB ρ p₀)
    (baseWeightedHom dP posF ρ p₀) (by positivity)
    (fun z ↦ norm_baseWeighted_le_of_average htri hρ hγ hq0 hq1 hqr hC' p₀ z)
    (fun w ↦ norm_baseWeighted_le_of_decay htri hρ hB₀ hS0 hS hh p₀ w) hsmall X

/-- **The kernel of the derivative of the linearising change** (CMP 102b (73)): for one marked
fine input `δ_b u`, `‖D′(B) (δ_b u) (c)‖ ≤ 2 γ e^{ρ r} q₀ e^{-ρ dP(c, b)} ‖u‖`, `q₀` a bound of the
weights `q c' b` of the input in the averages (`≈ L^{-j d}` for a fine bond of a block of level
`j`). -/
theorem norm_fderiv_linearizingChange_single_apply_le [DecidableEq F] (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A))) {A : F → V}
    (hA : A ∈ s) (hC : DifferentiableAt 𝕜 C (A - h (D A)))
    (htri : ∀ x y z, dP x z ≤ dP x y + dP y z) {ρ γ r δ₀ B₀ S q₀ : ℝ} (hρ : 0 ≤ ρ)
    (hγ : 0 ≤ γ) (hB₀ : 0 ≤ B₀) (hS0 : 0 ≤ S)
    {q : B → F → ℝ} (hq0 : ∀ c b, 0 ≤ q c b) (hq1 : ∀ c, ∑ b, q c b ≤ 1)
    (hqr : ∀ c b, q c b ≠ 0 → dP (posB c) (posF b) ≤ r)
    (hC' : ∀ v c, ‖fderiv 𝕜 C (A - h (D A)) v c‖ ≤ γ * ∑ b, q c b * ‖v b‖)
    (hh : ∀ X b, ‖h X b‖ ≤ B₀ * ∑ c, exp (-(δ₀ * dP (posF b) (posB c))) * ‖X c‖)
    (hS : ∀ b, ∑ c, exp (-((δ₀ - ρ) * dP (posF b) (posB c))) ≤ S)
    (hsmall : γ * exp (ρ * r) * (B₀ * S) ≤ 1 / 2) (b : F) (hq₀ : ∀ c, q c b ≤ q₀) (u : V)
    (c : B) :
    ‖fderiv 𝕜 D A (Pi.single b u) c‖ ≤
      2 * (γ * exp (ρ * r) * q₀ * ‖u‖) * exp (-(ρ * dP (posB c) (posF b))) := by
  set p₀ := posF b
  set C' := fderiv 𝕜 C (A - h (D A))
  set X := fderiv 𝕜 D A (Pi.single b u)
  have hq₀0 : 0 ≤ q₀ := (hq0 c b).trans (hq₀ c)
  -- `X = C′ (δ_b u) - C′ (h X)`
  have e : X = C' (Pi.single b u) - C' (h X) := by
    have := congrArg (fun T : (F → V) →L[𝕜] (B → V) ↦ T (Pi.single b u))
      (fderiv_linearizingChange h hs hD hfix hA hC)
    simpa [X, C'] using this
  -- the source term
  have hsrc : ‖baseWeighted dP posB ρ p₀ (C' (Pi.single b u))‖ ≤ γ * exp (ρ * r) * q₀ * ‖u‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c' ↦ ?_
    rw [norm_baseWeighted_apply]
    have hsum : ∑ b', q c' b' * ‖(Pi.single b u : F → V) b'‖ = q c' b * ‖u‖ := by
      rw [sum_eq_single b (fun b' _ hb' ↦ by simp [hb']) (by simp)]
      simp
    have h1 := hC' (Pi.single b u) c'
    rw [hsum] at h1
    by_cases hq : q c' b = 0
    · rw [hq, zero_mul, mul_zero] at h1
      have : ‖C' (Pi.single b u) c'‖ = 0 := le_antisymm h1 (norm_nonneg _)
      rw [this, mul_zero]
      positivity
    · have hd : dP (posB c') p₀ ≤ r := hqr c' b hq
      calc exp (ρ * dP (posB c') p₀) * ‖C' (Pi.single b u) c'‖
          ≤ exp (ρ * r) * (γ * (q c' b * ‖u‖)) :=
            mul_le_mul (exp_le_exp.2 (mul_le_mul_of_nonneg_left hd hρ)) h1 (norm_nonneg _)
              (exp_pos _).le
        _ ≤ exp (ρ * r) * (γ * (q₀ * ‖u‖)) := by gcongr; exact hq₀ c'
        _ = γ * exp (ρ * r) * q₀ * ‖u‖ := by ring
  have hX : ‖baseWeighted dP posB ρ p₀ X‖ ≤ 2 * (γ * exp (ρ * r) * q₀ * ‖u‖) := by
    have h₁ : ‖baseWeighted dP posB ρ p₀ (C' (h X))‖ ≤
        γ * exp (ρ * r) * (B₀ * S) * ‖baseWeighted dP posB ρ p₀ X‖ := by
      refine (norm_baseWeighted_le_of_average htri hρ hγ hq0 hq1 hqr hC' p₀ (h X)).trans ?_
      have h₂ := norm_baseWeighted_le_of_decay htri hρ hB₀ hS0 hS hh p₀ X
      calc γ * exp (ρ * r) * ‖baseWeighted dP posF ρ p₀ (h X)‖
          ≤ γ * exp (ρ * r) * (B₀ * S * ‖baseWeighted dP posB ρ p₀ X‖) := by gcongr
        _ = _ := by ring
    have h₃ : ‖baseWeighted dP posB ρ p₀ X‖ ≤ ‖baseWeighted dP posB ρ p₀ (C' (Pi.single b u))‖ +
        ‖baseWeighted dP posB ρ p₀ (C' (h X))‖ := by
      have : baseWeighted dP posB ρ p₀ X = baseWeighted dP posB ρ p₀ (C' (Pi.single b u)) -
          baseWeighted dP posB ρ p₀ (C' (h X)) := by
        rw [← baseWeightedHom_apply, ← baseWeightedHom_apply, ← baseWeightedHom_apply,
          ← map_sub, ← e]
      rw [this]
      exact norm_sub_le _ _
    have hw0 := norm_nonneg (baseWeighted dP posB ρ p₀ X)
    nlinarith
  have hext := norm_le_of_norm_baseWeighted_le hX c
  rwa [show p₀ = posF b from rfl] at hext

/-- **Decay of the second derivative with one marked input** (RS6 (4.8), second member, in the
marked-source norm; Lemma 3 with the unmarked input `W` bounded in the supremum norm): if
moreover `C″(B′)` is a local averaging in its first slot,
`‖C″(B′) v w c‖ ≤ γ₂ (∑_b q c b ‖v b‖) ‖w‖`, then
`‖D″(B) X W‖_{p₀} ≤ 2 γ₂ e^{ρ r} (1 + 2 B₀ S γ e^{ρ r}) (1 + ‖h‖ ‖D′(B)‖) ‖X‖_{p₀} ‖W‖`. -/
theorem norm_baseWeighted_fderiv_fderiv_linearizingChange_le (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A))) {A : F → V} (hA : A ∈ s)
    (hD₂ : DifferentiableAt 𝕜 (fderiv 𝕜 D) A)
    (hC₂ : DifferentiableAt 𝕜 (fderiv 𝕜 C) (A - h (D A)))
    (htri : ∀ x y z, dP x z ≤ dP x y + dP y z) {ρ γ γ₂ r δ₀ B₀ S : ℝ} (hρ : 0 ≤ ρ)
    (hγ : 0 ≤ γ) (hγ₂ : 0 ≤ γ₂) (hB₀ : 0 ≤ B₀) (hS0 : 0 ≤ S) {q : B → F → ℝ}
    (hq0 : ∀ c b, 0 ≤ q c b) (hq1 : ∀ c, ∑ b, q c b ≤ 1)
    (hqr : ∀ c b, q c b ≠ 0 → dP (posB c) (posF b) ≤ r)
    (hC' : ∀ v c, ‖fderiv 𝕜 C (A - h (D A)) v c‖ ≤ γ * ∑ b, q c b * ‖v b‖)
    (hC'' : ∀ v w c, ‖fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A)) v w c‖ ≤
      γ₂ * (∑ b, q c b * ‖v b‖) * ‖w‖)
    (hh : ∀ X b, ‖h X b‖ ≤ B₀ * ∑ c, exp (-(δ₀ * dP (posF b) (posB c))) * ‖X c‖)
    (hS : ∀ b, ∑ c, exp (-((δ₀ - ρ) * dP (posF b) (posB c))) ≤ S)
    (hsmall : γ * exp (ρ * r) * (B₀ * S) ≤ 1 / 2) (p₀ : P) (X W : F → V) :
    ‖baseWeighted dP posB ρ p₀ (fderiv 𝕜 (fderiv 𝕜 D) A X W)‖ ≤
      2 * (γ₂ * exp (ρ * r)) * (1 + B₀ * S * (2 * (γ * exp (ρ * r)))) *
        (1 + ‖h‖ * ‖fderiv 𝕜 D A‖) * ‖baseWeighted dP posF ρ p₀ X‖ * ‖W‖ := by
  set C' := fderiv 𝕜 C (A - h (D A))
  set C'' := fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A))
  set D' := fderiv 𝕜 D A
  set Z := fderiv 𝕜 (fderiv 𝕜 D) A X W
  set wX := ‖baseWeighted dP posF ρ p₀ X‖
  have hwX : 0 ≤ wX := norm_nonneg _
  -- `Z = C″(P′X)(P′W) - C′(h Z)`
  have e : Z = C'' (X - h (D' X)) (W - h (D' W)) - C' (h Z) :=
    eq_sub_of_add_eq (fderiv_fderiv_linearizingChange_apply h hs hD hfix hC hA hD₂ hC₂ X W)
  -- `P′X` in the weighted norm, `P′W` in the supremum norm
  have hD'w := norm_baseWeighted_fderiv_linearizingChange_le h hs hD hfix hA (hC A hA) htri hρ hγ
    hB₀ hS0 hq0 hq1 hqr hC' hh hS hsmall p₀ X
  have hPX : ‖baseWeighted dP posF ρ p₀ (X - h (D' X))‖ ≤
      (1 + B₀ * S * (2 * (γ * exp (ρ * r)))) * wX := by
    have e1 : baseWeighted dP posF ρ p₀ (X - h (D' X)) =
        baseWeighted dP posF ρ p₀ X - baseWeighted dP posF ρ p₀ (h (D' X)) := by
      rw [← baseWeightedHom_apply, ← baseWeightedHom_apply, ← baseWeightedHom_apply, map_sub]
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    have h2 := norm_baseWeighted_le_of_decay htri hρ hB₀ hS0 hS hh p₀ (D' X)
    have h3 : 0 ≤ B₀ * S := mul_nonneg hB₀ hS0
    calc wX + ‖baseWeighted dP posF ρ p₀ (h (D' X))‖
        ≤ wX + B₀ * S * (2 * (γ * exp (ρ * r)) * wX) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left hD'w h3)
      _ = (1 + B₀ * S * (2 * (γ * exp (ρ * r)))) * wX := by ring
  have hPW : ‖W - h (D' W)‖ ≤ (1 + ‖h‖ * ‖D'‖) * ‖W‖ := by
    refine (norm_sub_le _ _).trans ?_
    have := (h.le_opNorm (D' W)).trans (mul_le_mul_of_nonneg_left (D'.le_opNorm W) (norm_nonneg h))
    nlinarith [norm_nonneg W]
  -- the source term
  have hsrc : ‖baseWeighted dP posB ρ p₀ (C'' (X - h (D' X)) (W - h (D' W)))‖ ≤
      γ₂ * exp (ρ * r) * ((1 + B₀ * S * (2 * (γ * exp (ρ * r)))) * wX) *
        ((1 + ‖h‖ * ‖D'‖) * ‖W‖) := by
    have h1 := norm_baseWeighted_le_of_average htri hρ (mul_nonneg hγ₂ (norm_nonneg
      (W - h (D' W)))) hq0 hq1 hqr (T := fun v ↦ C'' v (W - h (D' W)))
      (fun v c ↦ by
        have := hC'' v (W - h (D' W)) c
        calc ‖C'' v (W - h (D' W)) c‖ ≤ γ₂ * (∑ b, q c b * ‖v b‖) * ‖W - h (D' W)‖ := this
          _ = γ₂ * ‖W - h (D' W)‖ * ∑ b, q c b * ‖v b‖ := by ring) p₀ (X - h (D' X))
    refine h1.trans ?_
    calc γ₂ * ‖W - h (D' W)‖ * exp (ρ * r) * ‖baseWeighted dP posF ρ p₀ (X - h (D' X))‖
        = γ₂ * exp (ρ * r) * ‖baseWeighted dP posF ρ p₀ (X - h (D' X))‖ *
            ‖W - h (D' W)‖ := by ring
      _ ≤ γ₂ * exp (ρ * r) * ((1 + B₀ * S * (2 * (γ * exp (ρ * r)))) * wX) *
            ((1 + ‖h‖ * ‖D'‖) * ‖W‖) := by gcongr
  -- the contraction
  have h₁ : ‖baseWeighted dP posB ρ p₀ (C' (h Z))‖ ≤
      γ * exp (ρ * r) * (B₀ * S) * ‖baseWeighted dP posB ρ p₀ Z‖ := by
    refine (norm_baseWeighted_le_of_average htri hρ hγ hq0 hq1 hqr hC' p₀ (h Z)).trans ?_
    have h₂ := norm_baseWeighted_le_of_decay htri hρ hB₀ hS0 hS hh p₀ Z
    calc γ * exp (ρ * r) * ‖baseWeighted dP posF ρ p₀ (h Z)‖
        ≤ γ * exp (ρ * r) * (B₀ * S * ‖baseWeighted dP posB ρ p₀ Z‖) := by gcongr
      _ = _ := by ring
  have h₃ : ‖baseWeighted dP posB ρ p₀ Z‖ ≤
      ‖baseWeighted dP posB ρ p₀ (C'' (X - h (D' X)) (W - h (D' W)))‖ +
        ‖baseWeighted dP posB ρ p₀ (C' (h Z))‖ := by
    have : baseWeighted dP posB ρ p₀ Z =
        baseWeighted dP posB ρ p₀ (C'' (X - h (D' X)) (W - h (D' W))) -
          baseWeighted dP posB ρ p₀ (C' (h Z)) := by
      rw [← baseWeightedHom_apply, ← baseWeightedHom_apply, ← baseWeightedHom_apply,
        ← map_sub, ← e]
    rw [this]
    exact norm_sub_le _ _
  have hZ0 := norm_nonneg (baseWeighted dP posB ρ p₀ Z)
  have hfin : ‖baseWeighted dP posB ρ p₀ Z‖ ≤
      2 * (γ₂ * exp (ρ * r) * ((1 + B₀ * S * (2 * (γ * exp (ρ * r)))) * wX) *
        ((1 + ‖h‖ * ‖D'‖) * ‖W‖)) := by nlinarith
  calc ‖baseWeighted dP posB ρ p₀ Z‖ ≤ _ := hfin
    _ = _ := by ring

/-- **Decay of the third derivative with one marked input** (RS6 (4.8), third member, in the
marked-source norm): from the identity of `fderiv_fderiv_fderiv_linearizingChange_apply`, if
moreover `C″` is symmetric and `C‴(B′)` is a local averaging in its first slot,
`‖C‴(B′) v w y c‖ ≤ γ₃ (∑_b q c b ‖v b‖) ‖w‖ ‖y‖`, then with `Z` marked and `X`, `W` bounded in
the supremum norm, `‖D‴ZXW‖_{p₀} ≤ 2 (T₁ + 2 T₂ + T₃) ‖Z‖_{p₀} ‖X‖ ‖W‖`, with
`T₁ = γ₃ e^{ρ r} p₁ p₁'²`, `T₂ = γ₂ e^{ρ r} p₁' B₀ S K₂`, `T₃ = γ₂ e^{ρ r} p₁ ‖h‖ ‖D″‖`,
`p₁ = 1 + 2 B₀ S γ e^{ρ r}`, `p₁' = 1 + ‖h‖ ‖D′‖` and `K₂ = 2 γ₂ e^{ρ r} p₁ p₁'` the constant of
`norm_baseWeighted_fderiv_fderiv_linearizingChange_le`. -/
theorem norm_baseWeighted_fderiv_fderiv_fderiv_linearizingChange_le (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A)))
    (hD₂ : ∀ A ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 D) A)
    (hC₂ : ∀ A ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 C) (A - h (D A))) {A : F → V} (hA : A ∈ s)
    (hD₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) A)
    (hC₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (A - h (D A)))
    (htri : ∀ x y z, dP x z ≤ dP x y + dP y z) {ρ γ γ₂ γ₃ r δ₀ B₀ S : ℝ} (hρ : 0 ≤ ρ)
    (hγ : 0 ≤ γ) (hγ₂ : 0 ≤ γ₂) (hγ₃ : 0 ≤ γ₃) (hB₀ : 0 ≤ B₀) (hS0 : 0 ≤ S)
    {q : B → F → ℝ} (hq0 : ∀ c b, 0 ≤ q c b) (hq1 : ∀ c, ∑ b, q c b ≤ 1)
    (hqr : ∀ c b, q c b ≠ 0 → dP (posB c) (posF b) ≤ r)
    (hC' : ∀ v c, ‖fderiv 𝕜 C (A - h (D A)) v c‖ ≤ γ * ∑ b, q c b * ‖v b‖)
    (hC'' : ∀ v w c, ‖fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A)) v w c‖ ≤
      γ₂ * (∑ b, q c b * ‖v b‖) * ‖w‖)
    (hC''s : ∀ v w, fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A)) v w =
      fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A)) w v)
    (hC''' : ∀ v w y c, ‖fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (A - h (D A)) v w y c‖ ≤
      γ₃ * (∑ b, q c b * ‖v b‖) * ‖w‖ * ‖y‖)
    (hh : ∀ X b, ‖h X b‖ ≤ B₀ * ∑ c, exp (-(δ₀ * dP (posF b) (posB c))) * ‖X c‖)
    (hS : ∀ b, ∑ c, exp (-((δ₀ - ρ) * dP (posF b) (posB c))) ≤ S)
    (hsmall : γ * exp (ρ * r) * (B₀ * S) ≤ 1 / 2) (p₀ : P) (Z X W : F → V) :
    ‖baseWeighted dP posB ρ p₀ (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) A Z X W)‖ ≤
      2 * (γ₃ * exp (ρ * r) * (1 + B₀ * S * (2 * (γ * exp (ρ * r)))) *
          (1 + ‖h‖ * ‖fderiv 𝕜 D A‖) ^ 2 +
        2 * (γ₂ * exp (ρ * r) * (1 + ‖h‖ * ‖fderiv 𝕜 D A‖) * (B₀ * S) *
          (2 * (γ₂ * exp (ρ * r)) * (1 + B₀ * S * (2 * (γ * exp (ρ * r)))) *
            (1 + ‖h‖ * ‖fderiv 𝕜 D A‖))) +
        γ₂ * exp (ρ * r) * (1 + B₀ * S * (2 * (γ * exp (ρ * r)))) *
          (‖h‖ * ‖fderiv 𝕜 (fderiv 𝕜 D) A‖)) *
        ‖baseWeighted dP posF ρ p₀ Z‖ * ‖X‖ * ‖W‖ := by
  set C' := fderiv 𝕜 C (A - h (D A))
  set C'' := fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A))
  set C''' := fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (A - h (D A))
  set D' := fderiv 𝕜 D A
  set D'' := fderiv 𝕜 (fderiv 𝕜 D) A
  set T := fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) A Z X W
  set e := exp (ρ * r)
  set p₁ := 1 + B₀ * S * (2 * (γ * e))
  set p₁' := 1 + ‖h‖ * ‖D'‖
  set K₂ := 2 * (γ₂ * e) * p₁ * p₁'
  set wZ := ‖baseWeighted dP posF ρ p₀ Z‖
  have he : 0 ≤ e := (exp_pos _).le
  have hp₁ : 0 ≤ p₁ := by positivity
  have hp₁' : 0 ≤ p₁' := by positivity
  have hBS : 0 ≤ B₀ * S := mul_nonneg hB₀ hS0
  have hwZ : 0 ≤ wZ := norm_nonneg _
  have hX0 := norm_nonneg X
  have hW0 := norm_nonneg W
  -- the identity
  have eT : T = C''' (Z - h (D' Z)) (X - h (D' X)) (W - h (D' W)) -
      C'' (h (D'' Z X)) (W - h (D' W)) - C'' (X - h (D' X)) (h (D'' Z W)) -
      C'' (Z - h (D' Z)) (h (D'' X W)) - C' (h T) :=
    eq_sub_of_add_eq (fderiv_fderiv_fderiv_linearizingChange_apply h hs hD hfix hC hD₂ hC₂ hA
      hD₃ hC₃ Z X W)
  -- `P′` in the two norms
  have hD'w := norm_baseWeighted_fderiv_linearizingChange_le h hs hD hfix hA (hC A hA) htri hρ hγ
    hB₀ hS0 hq0 hq1 hqr hC' hh hS hsmall p₀ Z
  have hPZ : ‖baseWeighted dP posF ρ p₀ (Z - h (D' Z))‖ ≤ p₁ * wZ := by
    have e1 : baseWeighted dP posF ρ p₀ (Z - h (D' Z)) =
        baseWeighted dP posF ρ p₀ Z - baseWeighted dP posF ρ p₀ (h (D' Z)) := by
      rw [← baseWeightedHom_apply, ← baseWeightedHom_apply, ← baseWeightedHom_apply, map_sub]
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    have h2 := norm_baseWeighted_le_of_decay htri hρ hB₀ hS0 hS hh p₀ (D' Z)
    calc wZ + ‖baseWeighted dP posF ρ p₀ (h (D' Z))‖
        ≤ wZ + B₀ * S * (2 * (γ * e) * wZ) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left hD'w hBS)
      _ = p₁ * wZ := by ring
  have hP : ∀ Y : F → V, ‖Y - h (D' Y)‖ ≤ p₁' * ‖Y‖ := fun Y ↦ by
    refine (norm_sub_le _ _).trans ?_
    have := (h.le_opNorm (D' Y)).trans
      (mul_le_mul_of_nonneg_left (D'.le_opNorm Y) (norm_nonneg h))
    nlinarith [norm_nonneg Y]
  -- `D″` with the marked input first
  have hD''w : ∀ Y : F → V, ‖baseWeighted dP posB ρ p₀ (D'' Z Y)‖ ≤ K₂ * wZ * ‖Y‖ := fun Y ↦
    norm_baseWeighted_fderiv_fderiv_linearizingChange_le h hs hD hfix hC hA (hD₂ A hA)
      (hC₂ A hA) htri hρ hγ hγ₂ hB₀ hS0 hq0 hq1 hqr hC' hC'' hh hS hsmall p₀ Z Y
  have hhD'' : ∀ Y : F → V, ‖baseWeighted dP posF ρ p₀ (h (D'' Z Y))‖ ≤
      B₀ * S * (K₂ * wZ * ‖Y‖) := fun Y ↦
    (norm_baseWeighted_le_of_decay htri hρ hB₀ hS0 hS hh p₀ (D'' Z Y)).trans
      (mul_le_mul_of_nonneg_left (hD''w Y) hBS)
  -- the four source terms
  have h1 : ‖baseWeighted dP posB ρ p₀ (C''' (Z - h (D' Z)) (X - h (D' X)) (W - h (D' W)))‖ ≤
      γ₃ * e * p₁ * p₁' ^ 2 * wZ * ‖X‖ * ‖W‖ := by
    have hc : 0 ≤ γ₃ * ‖X - h (D' X)‖ * ‖W - h (D' W)‖ := by positivity
    have h0 := norm_baseWeighted_le_of_average htri hρ hc hq0 hq1 hqr
      (T := fun v ↦ C''' v (X - h (D' X)) (W - h (D' W)))
      (fun v c ↦ (hC''' v _ _ c).trans_eq (by ring)) p₀ (Z - h (D' Z))
    refine h0.trans ?_
    have hX' := hP X
    have hW' := hP W
    calc γ₃ * ‖X - h (D' X)‖ * ‖W - h (D' W)‖ * e *
          ‖baseWeighted dP posF ρ p₀ (Z - h (D' Z))‖
        ≤ γ₃ * (p₁' * ‖X‖) * (p₁' * ‖W‖) * e * (p₁ * wZ) := by gcongr
      _ = γ₃ * e * p₁ * p₁' ^ 2 * wZ * ‖X‖ * ‖W‖ := by ring
  have h2 : ∀ Y Y' : F → V,
      ‖baseWeighted dP posB ρ p₀ (C'' (h (D'' Z Y)) (Y' - h (D' Y')))‖ ≤
        γ₂ * e * p₁' * (B₀ * S) * K₂ * wZ * ‖Y‖ * ‖Y'‖ := fun Y Y' ↦ by
    have hc : 0 ≤ γ₂ * ‖Y' - h (D' Y')‖ := by positivity
    have h0 := norm_baseWeighted_le_of_average htri hρ hc hq0 hq1 hqr
      (T := fun v ↦ C'' v (Y' - h (D' Y'))) (fun v c ↦ (hC'' v _ c).trans_eq (by ring)) p₀
      (h (D'' Z Y))
    refine h0.trans ?_
    have hY' := hP Y'
    calc γ₂ * ‖Y' - h (D' Y')‖ * e * ‖baseWeighted dP posF ρ p₀ (h (D'' Z Y))‖
        ≤ γ₂ * (p₁' * ‖Y'‖) * e * (B₀ * S * (K₂ * wZ * ‖Y‖)) := by
          gcongr
          exact hhD'' Y
      _ = γ₂ * e * p₁' * (B₀ * S) * K₂ * wZ * ‖Y‖ * ‖Y'‖ := by ring
  have h4 : ‖baseWeighted dP posB ρ p₀ (C'' (Z - h (D' Z)) (h (D'' X W)))‖ ≤
      γ₂ * e * p₁ * (‖h‖ * ‖D''‖) * wZ * ‖X‖ * ‖W‖ := by
    have hc : 0 ≤ γ₂ * ‖h (D'' X W)‖ := by positivity
    have h0 := norm_baseWeighted_le_of_average htri hρ hc hq0 hq1 hqr
      (T := fun v ↦ C'' v (h (D'' X W))) (fun v c ↦ (hC'' v _ c).trans_eq (by ring)) p₀
      (Z - h (D' Z))
    refine h0.trans ?_
    have hhw : ‖h (D'' X W)‖ ≤ ‖h‖ * ‖D''‖ * ‖X‖ * ‖W‖ := by
      refine (h.le_opNorm _).trans ?_
      have := D''.le_opNorm₂ X W
      calc ‖h‖ * ‖D'' X W‖ ≤ ‖h‖ * (‖D''‖ * ‖X‖ * ‖W‖) := by gcongr
        _ = _ := by ring
    calc γ₂ * ‖h (D'' X W)‖ * e * ‖baseWeighted dP posF ρ p₀ (Z - h (D' Z))‖
        ≤ γ₂ * (‖h‖ * ‖D''‖ * ‖X‖ * ‖W‖) * e * (p₁ * wZ) := by gcongr
      _ = γ₂ * e * p₁ * (‖h‖ * ‖D''‖) * wZ * ‖X‖ * ‖W‖ := by ring
  -- the contraction
  have h5 : ‖baseWeighted dP posB ρ p₀ (C' (h T))‖ ≤
      γ * e * (B₀ * S) * ‖baseWeighted dP posB ρ p₀ T‖ := by
    refine (norm_baseWeighted_le_of_average htri hρ hγ hq0 hq1 hqr hC' p₀ (h T)).trans ?_
    have h₂ := norm_baseWeighted_le_of_decay htri hρ hB₀ hS0 hS hh p₀ T
    calc γ * e * ‖baseWeighted dP posF ρ p₀ (h T)‖
        ≤ γ * e * (B₀ * S * ‖baseWeighted dP posB ρ p₀ T‖) := by gcongr
      _ = _ := by ring
  have hs3 : C'' (X - h (D' X)) (h (D'' Z W)) = C'' (h (D'' Z W)) (X - h (D' X)) := by
    rw [hC''s]
  have hsum : ‖baseWeighted dP posB ρ p₀ T‖ ≤
      ‖baseWeighted dP posB ρ p₀ (C''' (Z - h (D' Z)) (X - h (D' X)) (W - h (D' W)))‖ +
        ‖baseWeighted dP posB ρ p₀ (C'' (h (D'' Z X)) (W - h (D' W)))‖ +
        ‖baseWeighted dP posB ρ p₀ (C'' (h (D'' Z W)) (X - h (D' X)))‖ +
        ‖baseWeighted dP posB ρ p₀ (C'' (Z - h (D' Z)) (h (D'' X W)))‖ +
        ‖baseWeighted dP posB ρ p₀ (C' (h T))‖ := by
    have : baseWeighted dP posB ρ p₀ T =
        baseWeightedHom dP posB ρ p₀ (C''' (Z - h (D' Z)) (X - h (D' X)) (W - h (D' W))) -
          baseWeightedHom dP posB ρ p₀ (C'' (h (D'' Z X)) (W - h (D' W))) -
          baseWeightedHom dP posB ρ p₀ (C'' (h (D'' Z W)) (X - h (D' X))) -
          baseWeightedHom dP posB ρ p₀ (C'' (Z - h (D' Z)) (h (D'' X W))) -
          baseWeightedHom dP posB ρ p₀ (C' (h T)) := by
      rw [← map_sub, ← map_sub, ← map_sub, ← map_sub, ← hs3, ← eT, baseWeightedHom_apply]
    rw [this, baseWeightedHom_apply, baseWeightedHom_apply, baseWeightedHom_apply,
      baseWeightedHom_apply, baseWeightedHom_apply]
    set a₁ := baseWeighted dP posB ρ p₀ (C''' (Z - h (D' Z)) (X - h (D' X)) (W - h (D' W)))
    set a₂ := baseWeighted dP posB ρ p₀ (C'' (h (D'' Z X)) (W - h (D' W)))
    set a₃ := baseWeighted dP posB ρ p₀ (C'' (h (D'' Z W)) (X - h (D' X)))
    set a₄ := baseWeighted dP posB ρ p₀ (C'' (Z - h (D' Z)) (h (D'' X W)))
    set a₅ := baseWeighted dP posB ρ p₀ (C' (h T))
    have n1 := norm_sub_le (a₁ - a₂ - a₃ - a₄) a₅
    have n2 := norm_sub_le (a₁ - a₂ - a₃) a₄
    have n3 := norm_sub_le (a₁ - a₂) a₃
    have n4 := norm_sub_le a₁ a₂
    linarith
  have hT0 := norm_nonneg (baseWeighted dP posB ρ p₀ T)
  have hZX := h2 X W
  have hZW := h2 W X
  have hc5 : γ * e * (B₀ * S) * ‖baseWeighted dP posB ρ p₀ T‖ ≤
      1 / 2 * ‖baseWeighted dP posB ρ p₀ T‖ := mul_le_mul_of_nonneg_right hsmall hT0
  have hfin : ‖baseWeighted dP posB ρ p₀ T‖ ≤
      2 * (γ₃ * e * p₁ * p₁' ^ 2 * wZ * ‖X‖ * ‖W‖ +
        γ₂ * e * p₁' * (B₀ * S) * K₂ * wZ * ‖X‖ * ‖W‖ +
        γ₂ * e * p₁' * (B₀ * S) * K₂ * wZ * ‖W‖ * ‖X‖ +
        γ₂ * e * p₁ * (‖h‖ * ‖D''‖) * wZ * ‖X‖ * ‖W‖) := by linarith
  refine hfin.trans (le_of_eq ?_)
  simp only [K₂]
  ring

end Linearizing

/-! ### The two-sided kernel of the derivative -/

section TwoSided

open scoped NNReal

variable {𝕜 F B P : Type*} [RCLike 𝕜] [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B]
  [PseudoMetricSpace P]

/-- **The two-sided kernel bound of the derivative of the linearising change** (RS6 (4.8), first
member, in the two-sided norm of RS6 (3.4)): from `(1 + C′(B′) h) D′(B) = C′(B′)`
(`one_add_comp_comp_fderiv_linearizingChange`), if the measured kernels of `C′(B′)` and of `h` are
two-sided bounded by `c` and `b` with `c b < 1`, then the measured kernel of `D′(B)` is two-sided
bounded by `c / (1 - c b)` (`Matrix.IsKernelBounded.of_measuredMul_one_add_eq`). -/
theorem isKernelBounded_measuredKernelOf_fderiv_linearizingChange
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) {C D : (F → 𝕜) → (B → 𝕜)} {s : Set (F → 𝕜)} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A))) {A : F → 𝕜}
    (hA : A ∈ s) (hC : DifferentiableAt 𝕜 C (A - h (D A))) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {pF : F → P} {pB : B → P} {μF : F → ℝ} {μB : B → ℝ} {WF WFs : F → ℝ} {WB WBs : B → ℝ}
    (hμF : ∀ x, μF x ≠ 0) (hμB : ∀ c, μB c ≠ 0) (hWF : ∀ x, WF x ≠ 0) (hWFs : ∀ x, WFs x ≠ 0)
    (hWB : ∀ c, WB c ≠ 0) (hWBs : ∀ c, WBs c ≠ 0) {c b : ℝ≥0}
    (hC' : Matrix.IsKernelBounded ρ pB pF μB μF WB WBs WF WFs
      (Matrix.measuredKernelOf μF (fderiv 𝕜 C (A - h (D A)))) c)
    (hh : Matrix.IsKernelBounded ρ pF pB μF μB WF WFs WB WBs (Matrix.measuredKernelOf μB h) b)
    (hq : c * b < 1) :
    Matrix.IsKernelBounded ρ pB pF μB μF WB WBs WF WFs
      (Matrix.measuredKernelOf μF (fderiv 𝕜 D A)) (1 / (1 - c * b) * c) := by
  have e := one_add_comp_comp_fderiv_linearizingChange h hs hD hfix hA hC
  have hK := congrArg (Matrix.measuredKernelOf μF) e
  rw [Matrix.measuredKernelOf_comp hμB, Matrix.measuredKernelOf_add,
    ContinuousLinearMap.one_def, Matrix.measuredKernelOf_id,
    Matrix.measuredKernelOf_comp hμF] at hK
  exact (hC'.mul hρ hWF hWFs hh).of_measuredMul_one_add_eq hρ hμB hWB hWBs hq hC' hK

end TwoSided

/-! ### The three-index kernel of the second derivative -/

section SecondKernel

open scoped NNReal Kronecker

variable {𝕜 F B P : Type*} [RCLike 𝕜] [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B]
  [PseudoMetricSpace P]

/-- **The second derivative of the linearising change as an identity of three-index kernels**
(research note rs103 (4.1), §9 (3)): from `D″XW + C′(B′) h D″XW = C″(B′)(P′X)(P′W)`
(`fderiv_fderiv_linearizingChange_apply`), with `K = K(C′(B′) h)` and `P′ = 1 - h D′(B)`,
`(𝟙 + K) ⋆ K(D″) = K(C″) ⋆ (K(P′) ⊗ K(P′))` (`Matrix.measuredMul_one_add_measuredKernelOf₂_eq`). -/
theorem measuredMul_one_add_measuredKernelOf₂_fderiv_fderiv_linearizingChange
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) {C D : (F → 𝕜) → (B → 𝕜)} {s : Set (F → 𝕜)} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A))) {A : F → 𝕜} (hA : A ∈ s)
    (hD₂ : DifferentiableAt 𝕜 (fderiv 𝕜 D) A)
    (hC₂ : DifferentiableAt 𝕜 (fderiv 𝕜 C) (A - h (D A))) {μF : F → ℝ} {μB : B → ℝ}
    (hμF : ∀ x, μF x ≠ 0) (hμB : ∀ c, μB c ≠ 0) :
    Matrix.measuredMul μB
        (Matrix.measuredOne μB + Matrix.measuredKernelOf μB (fderiv 𝕜 C (A - h (D A)) ∘L h))
        (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) A)) =
      Matrix.measuredMul (fun z : F × F ↦ μF z.1 * μF z.2)
        (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A))))
        (Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A) ⊗ₖ
          Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A)) :=
  Matrix.measuredMul_one_add_measuredKernelOf₂_eq hμB hμF hμF μF μF fun X W ↦
    fderiv_fderiv_linearizingChange_apply h hs hD hfix hC hA hD₂ hC₂ X W

/-- **The transposed form** of
`measuredMul_one_add_measuredKernelOf₂_fderiv_fderiv_linearizingChange`: the same identity for
`K(D″ᵀ)` and `K(C″ᵀ)` (`ContinuousLinearMap.flip`); `K(D″ᵀ)` is the three-index kernel of the
derivative of the kernel family of `D′` (`Matrix.measuredKernelOf_apply_eq_contractKernel`). -/
theorem measuredMul_one_add_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) {C D : (F → 𝕜) → (B → 𝕜)} {s : Set (F → 𝕜)} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A))) {A : F → 𝕜} (hA : A ∈ s)
    (hD₂ : DifferentiableAt 𝕜 (fderiv 𝕜 D) A)
    (hC₂ : DifferentiableAt 𝕜 (fderiv 𝕜 C) (A - h (D A))) {μF : F → ℝ} {μB : B → ℝ}
    (hμF : ∀ x, μF x ≠ 0) (hμB : ∀ c, μB c ≠ 0) :
    Matrix.measuredMul μB
        (Matrix.measuredOne μB + Matrix.measuredKernelOf μB (fderiv 𝕜 C (A - h (D A)) ∘L h))
        (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) A).flip) =
      Matrix.measuredMul (fun z : F × F ↦ μF z.1 * μF z.2)
        (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A))).flip)
        (Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A) ⊗ₖ
          Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A)) :=
  Matrix.measuredMul_one_add_measuredKernelOf₂_eq hμB hμF hμF μF μF fun X W ↦
    fderiv_fderiv_linearizingChange_apply h hs hD hfix hC hA hD₂ hC₂ W X

/-- **The contraction bound of the second derivative of the linearising change** (research note
rs103 (6.4)–(6.5), the bound `D₂` of the tensor `t = d″`, reduced to `C″`; §9 (3)): if the kernel
`K` of `C′(B′) h` is two-sided bounded by `q < 1` (rate `ρ' ≥ 0`), the kernel of
`P′ = 1 - h D′(B)` by `b_P` and `b_Q` in the normalizers of the two inputs (rate `ρ ≥ 0`), and the
three-index kernel of `C″(B′)ᵀ` is bounded for contractions of its output by `d₂`, then the
three-index kernel of `D″(B)ᵀ` is bounded for contractions of its output by
`(1 - q)⁻¹ b_P d₂ b_Q`. At the normalizers of `Matrix.isKernelBounded_remainderHessian`
(`W_J = W_K⋆`, `W_J⋆ = W_K`) the two hypotheses on `P′` coincide: `D₂ = (1 - q)⁻¹ b_{P′}² d₂`.
Auxiliary toward T. Bałaban, CMP 102 (1985), 277, (189); NOT the source statement: the bounds of
`C′(B′)`, `h`, `C″(B′)` on the source objects are owed (Divergences row CMP102b-P4-C4). -/
theorem isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) {C D : (F → 𝕜) → (B → 𝕜)} {s : Set (F → 𝕜)} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A))) {A : F → 𝕜} (hA : A ∈ s)
    (hD₂ : DifferentiableAt 𝕜 (fderiv 𝕜 D) A)
    (hC₂ : DifferentiableAt 𝕜 (fderiv 𝕜 C) (A - h (D A))) {μF : F → ℝ} {μB : B → ℝ}
    (hμF : ∀ x, μF x ≠ 0) (hμB : ∀ c, μB c ≠ 0) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    {pF : F → P} {pB : B → P} {W Wf : B → ℝ} {WJ WJs WK WKs : F → ℝ} (hW : ∀ c, W c ≠ 0)
    (hWf : ∀ c, Wf c ≠ 0) (hWJ : ∀ x, WJ x ≠ 0) (hWJs : ∀ x, WJs x ≠ 0) (hWK : ∀ y, WK y ≠ 0)
    (hWKs : ∀ y, WKs y ≠ 0) {q bP bQ d₂ : ℝ≥0}
    (hK : Matrix.IsKernelBounded ρ' pB pB μB μB W Wf W Wf
      (Matrix.measuredKernelOf μB (fderiv 𝕜 C (A - h (D A)) ∘L h)) q) (hq : q < 1)
    (hP : Matrix.IsKernelBounded ρ pF pF μF μF WJs WJ WJs WJ
      (Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A)) bP)
    (hQ : Matrix.IsKernelBounded ρ pF pF μF μF WK WKs WK WKs
      (Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A)) bQ)
    (hT : Matrix.IsContractBounded ρ pF pF μB μF μF Wf WJ WJs WK WKs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A))).flip) d₂) :
    Matrix.IsContractBounded ρ pF pF μB μF μF Wf WJ WJs WK WKs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) A).flip)
      (1 / (1 - q) * (bP * d₂ * bQ)) :=
  Matrix.IsContractBounded.of_measuredMul_one_add_eq hρ' hμB hW hWf hK hq
    (hT.measuredMul_kronecker hρ hWJ hWJs hWK hWKs hP hQ)
    (measuredMul_one_add_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange h hs hD hfix hC
      hA hD₂ hC₂ hμF hμB)

/-- **The contraction bound of the second derivative from the bounds of `C′`, `h`, `C″`**
(research note rs103 (4.4) `t_* = n c₂ P_*²` in the two-marked-leg contraction norm (6.3); the
bound `D₂` of (6.5)): if the kernels of `C′(B′)` and `h` are two-sided bounded by `c` and `b` with
`c b < 1` and the three-index kernel of `C″(B′)ᵀ` is bounded for contractions of its output by
`d₂`, at the normalizers of `Matrix.isKernelBounded_remainderHessian` (fine `W_F`, `W_F⋆`, coarse
`W_B`, `W_B⋆`, one rate `ρ ≥ 0`), then with `d₁ = (1 - c b)⁻¹ c`
(`isKernelBounded_measuredKernelOf_fderiv_linearizingChange`) the three-index kernel of `D″(B)ᵀ`
is bounded for contractions of its output by `(1 - c b)⁻¹ (1 + b d₁) d₂ (1 + b d₁)`. Auxiliary
toward T. Bałaban, CMP 102 (1985), 277, (189); NOT the source statement: `c`, `b`, `d₂` on the
source objects are owed (Divergences row CMP102b-P4-C4). -/
theorem isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange_of_le
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) {C D : (F → 𝕜) → (B → 𝕜)} {s : Set (F → 𝕜)} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A))) {A : F → 𝕜} (hA : A ∈ s)
    (hD₂ : DifferentiableAt 𝕜 (fderiv 𝕜 D) A)
    (hC₂ : DifferentiableAt 𝕜 (fderiv 𝕜 C) (A - h (D A))) {μF : F → ℝ} {μB : B → ℝ}
    (hμF : ∀ x, μF x ≠ 0) (hμB : ∀ c, μB c ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) {pF : F → P}
    {pB : B → P} {WF WFs : F → ℝ} {WB WBs : B → ℝ} (hWF : ∀ x, WF x ≠ 0)
    (hWFs : ∀ x, WFs x ≠ 0) (hWB : ∀ c, WB c ≠ 0) (hWBs : ∀ c, WBs c ≠ 0) {c b d₂ : ℝ≥0}
    (hC' : Matrix.IsKernelBounded ρ pB pF μB μF WB WBs WF WFs
      (Matrix.measuredKernelOf μF (fderiv 𝕜 C (A - h (D A)))) c)
    (hh : Matrix.IsKernelBounded ρ pF pB μF μB WF WFs WB WBs (Matrix.measuredKernelOf μB h) b)
    (hq : c * b < 1)
    (hT : Matrix.IsContractBounded ρ pF pF μB μF μF WBs WFs WF WF WFs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A))).flip) d₂) :
    Matrix.IsContractBounded ρ pF pF μB μF μF WBs WFs WF WF WFs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) A).flip)
      (1 / (1 - c * b) * ((1 + b * (1 / (1 - c * b) * c)) * d₂ *
        (1 + b * (1 / (1 - c * b) * c)))) := by
  have hD' := isKernelBounded_measuredKernelOf_fderiv_linearizingChange h hs hD hfix hA
    (hC A hA) hρ hμF hμB hWF hWFs hWB hWBs hC' hh hq
  have hP := Matrix.isKernelBounded_measuredKernelOf_one_sub_comp hρ hμF hμB hWF hWFs hWB hWBs
    hh hD'
  have hK : Matrix.IsKernelBounded ρ pB pB μB μB WB WBs WB WBs
      (Matrix.measuredKernelOf μB (fderiv 𝕜 C (A - h (D A)) ∘L h)) (c * b) := by
    rw [Matrix.measuredKernelOf_comp hμF]
    exact hC'.mul hρ hWF hWFs hh
  exact isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange h hs hD hfix
    hC hA hD₂ hC₂ hμF hμB hρ hρ hWB hWBs hWFs hWF hWF hWFs hK hq hP hP hT

omit [DecidableEq B] in
/-- **The remainder tensor along a segment** (research note rs103 (4.5), the bound `D₃ r` of the
tensor `t₃ = d″(x) - d″(0)` in (6.5), in the contraction norm (6.3); reduction to the third
derivative): if `D″` is differentiable at every point `s A`, `s ∈ [0, 1]`, and the three-index
kernels of `(D‴(s A) A)ᵀ` are bounded for contractions of their output by `b`, then so is
`K(D″(A)ᵀ) - K(D″(0)ᵀ)` (`Matrix.IsContractBounded.sub_of_hasDerivAt`). At a flat point of a
linearising change `D″(0) = C″(0)` (`fderiv_fderiv_linearizingChange_zero`). Auxiliary toward
T. Bałaban, CMP 102 (1985), 277, (189); NOT the source statement: the kernel bound of `D‴` (from
`fderiv_fderiv_fderiv_linearizingChange_apply`) is owed (Divergences row CMP102b-P4-C4). -/
theorem isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_sub
    {D : (F → 𝕜) → (B → 𝕜)} {A : F → 𝕜}
    (hD₃ : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) ((s : 𝕜) • A))
    {μF : F → ℝ} {μB : B → ℝ} {ρ : ℝ} {pF : F → P} {Wf : B → ℝ} {WJ WJs WK WKs : F → ℝ}
    {b : ℝ≥0} (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, Matrix.IsContractBounded ρ pF pF μB μF μF Wf WJ
      WJs WK WKs (Matrix.measuredKernelOf₂ μF μF
        (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) ((s : 𝕜) • A) A).flip) b) :
    Matrix.IsContractBounded ρ pF pF μB μF μF Wf WJ WJs WK WKs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) A).flip -
        Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) 0).flip) b := by
  have h := Matrix.IsContractBounded.sub_of_hasDerivAt
    (T := fun s : ℝ ↦ Matrix.measuredKernelOf₂ μF μF
      (fderiv 𝕜 (fderiv 𝕜 D) ((s : 𝕜) • A)).flip)
    (T' := fun s : ℝ ↦ Matrix.measuredKernelOf₂ μF μF
      (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) ((s : 𝕜) • A) A).flip) ?_ hb
  · simpa only [RCLike.ofReal_one, RCLike.ofReal_zero, one_smul, zero_smul] using h
  · rintro c ⟨i, j⟩ s hs
    have hγ : HasDerivAt (fun s : ℝ ↦ (s : 𝕜) • A) A s := by
      simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt.smul_const (x := s) A
    have hΦ₀ := ((hD₃ s hs).hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single j 1) ((s : 𝕜) • A))).clm_apply
      (hasFDerivAt_const (Pi.single i 1) ((s : 𝕜) • A))
    have hΦ := ((hasFDerivAt_pi'.1 hΦ₀ c).restrictScalars ℝ).comp_hasDerivAt s hγ
    simp only [Function.comp_def] at hΦ
    simp only [Matrix.measuredKernelOf₂_apply, ContinuousLinearMap.flip_apply]
    convert hΦ.const_smul (μF i * μF j)⁻¹ using 2
    simp

omit [DecidableEq B] in
/-- **The remainder tensor of the linearising change** (research note rs103 (6.4)–(6.5): the
tensor `t₃ = d″(x) - C″(0)` at a flat point, `D 0 = 0`, `C′(0) = 0`): with the hypotheses of
`isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_sub`, `K(D″(A)ᵀ) - K(C″(0)ᵀ)` is bounded
for contractions of its output by `b` (`fderiv_fderiv_linearizingChange_zero`). Auxiliary toward
T. Bałaban, CMP 102 (1985), 277, (189); NOT the source statement (Divergences row
CMP102b-P4-C4). -/
theorem isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange_sub
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) {C D : (F → 𝕜) → (B → 𝕜)} {s : Set (F → 𝕜)} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A))) (h0 : (0 : F → 𝕜) ∈ s)
    (hD₂0 : DifferentiableAt 𝕜 (fderiv 𝕜 D) 0) (hC₂0 : DifferentiableAt 𝕜 (fderiv 𝕜 C) 0)
    (hD0 : D 0 = 0) (hC0 : fderiv 𝕜 C 0 = 0) {A : F → 𝕜}
    (hD₃ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) ((t : 𝕜) • A))
    {μF : F → ℝ} {μB : B → ℝ} {ρ : ℝ} {pF : F → P} {Wf : B → ℝ} {WJ WJs WK WKs : F → ℝ}
    {b : ℝ≥0} (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.IsContractBounded ρ pF pF μB μF μF Wf WJ
      WJs WK WKs (Matrix.measuredKernelOf₂ μF μF
        (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) ((t : 𝕜) • A) A).flip) b) :
    Matrix.IsContractBounded ρ pF pF μB μF μF Wf WJ WJs WK WKs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) A).flip -
        Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 C) 0).flip) b := by
  rw [← fderiv_fderiv_linearizingChange_zero h hs hD hfix hC h0 hD₂0 hC₂0 hD0 hC0]
  exact isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_sub hD₃ hb

/-- **The third derivative of the linearising change at a fixed first input as an identity of
three-index kernels** (research note rs103 (4.3), transposed): with `K = K(C′(B′) h)`,
`P′ = 1 - h D′(B)` and `E = h D″(B) Z`,
`(𝟙 + K) ⋆ K((D‴(B) Z)ᵀ) = K((C‴(B′)(P′Z))ᵀ) ⋆ (K(P′) ⊗ K(P′)) - K(C″(B′)ᵀ) ⋆ (K(P′) ⊗ K(E))
- K(C″(B′)ᵀ) ⋆ (K(E) ⊗ K(P′)) - K(C″(B′)(P′Z) h) ⋆ K(D″(B)ᵀ)`
(`fderiv_fderiv_fderiv_linearizingChange_apply`,
`Matrix.measuredMul_one_add_measuredKernelOf₂_eq_sub`). -/
theorem measuredMul_one_add_measuredKernelOf₂_flip_fderiv_fderiv_fderiv_linearizingChange
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) {C D : (F → 𝕜) → (B → 𝕜)} {s : Set (F → 𝕜)} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A)))
    (hD₂ : ∀ A ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 D) A)
    (hC₂ : ∀ A ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 C) (A - h (D A))) {A : F → 𝕜} (hA : A ∈ s)
    (hD₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) A)
    (hC₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (A - h (D A))) (Z : F → 𝕜)
    {μF : F → ℝ} {μB : B → ℝ} (hμF : ∀ x, μF x ≠ 0) (hμB : ∀ c, μB c ≠ 0) :
    Matrix.measuredMul μB
        (Matrix.measuredOne μB + Matrix.measuredKernelOf μB (fderiv 𝕜 C (A - h (D A)) ∘L h))
        (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) A Z).flip) =
      Matrix.measuredMul (fun z : F × F ↦ μF z.1 * μF z.2)
          (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (A - h (D A))
            ((1 - h ∘L fderiv 𝕜 D A) Z)).flip)
          (Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A) ⊗ₖ
            Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A)) -
        Matrix.measuredMul (fun z : F × F ↦ μF z.1 * μF z.2)
          (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A))).flip)
          (Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A) ⊗ₖ
            Matrix.measuredKernelOf μF (h ∘L fderiv 𝕜 (fderiv 𝕜 D) A Z)) -
        Matrix.measuredMul (fun z : F × F ↦ μF z.1 * μF z.2)
          (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A))).flip)
          (Matrix.measuredKernelOf μF (h ∘L fderiv 𝕜 (fderiv 𝕜 D) A Z) ⊗ₖ
            Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A)) -
        Matrix.measuredMul μB (Matrix.measuredKernelOf μB
            (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A)) ((1 - h ∘L fderiv 𝕜 D A) Z) ∘L h))
          (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) A).flip) :=
  Matrix.measuredMul_one_add_measuredKernelOf₂_eq_sub hμB hμF hμF μF μF fun X W ↦
    fderiv_fderiv_fderiv_linearizingChange_apply h hs hD hfix hC hD₂ hC₂ hA hD₃ hC₃ Z W X

/-- **The contraction bound of the third derivative at a fixed first input** (research note
rs103 (4.4) `u_* = n (c₃ P_*³ + 3 c₂ h t_* P_*)` in the two-marked-leg contraction norm (6.3);
reduction): from
`measuredMul_one_add_measuredKernelOf₂_flip_fderiv_fderiv_fderiv_linearizingChange`, if `K` is
two-sided bounded by `q < 1` (rate `ρ' ≥ 0`), `K(P′)` by `b_P`, `b_Q` and `K(h D″(B) Z)` by `e_J`,
`e_K` in the normalizers of the two inputs (rate `ρ ≥ 0`), `K((C‴(B′)(P′Z))ᵀ)`, `K(C″(B′)ᵀ)`,
`K(D″(B)ᵀ)` are bounded for contractions of their output by `c₃`, `d₂`, `D₂` and
`K(C″(B′)(P′Z) h)` is two-sided bounded by `s₄` (rate `ρ'`), then `K((D‴(B) Z)ᵀ)` is bounded for
contractions of its output by `(1 - q)⁻¹ (b_P c₃ b_Q + b_P d₂ e_K + e_J d₂ b_Q + s₄ D₂)`.
Auxiliary toward T. Bałaban, CMP 102 (1985), 277, (189); NOT the source statement: `c₃`, `e`,
`s₄` (linear in `Z`) need the input-contracted bounds of `C‴`, `C″`, `D″` on the source objects
(Divergences row CMP102b-P4-C4); `D₂` is
`isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange_of_le`. -/
theorem isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_fderiv_linearizingChange
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) {C D : (F → 𝕜) → (B → 𝕜)} {s : Set (F → 𝕜)} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A)))
    (hD₂ : ∀ A ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 D) A)
    (hC₂ : ∀ A ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 C) (A - h (D A))) {A : F → 𝕜} (hA : A ∈ s)
    (hD₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) A)
    (hC₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (A - h (D A))) (Z : F → 𝕜)
    {μF : F → ℝ} {μB : B → ℝ} (hμF : ∀ x, μF x ≠ 0) (hμB : ∀ c, μB c ≠ 0) {ρ ρ' : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') {pF : F → P} {pB : B → P} {W Wf : B → ℝ}
    {WJ WJs WK WKs : F → ℝ} (hW : ∀ c, W c ≠ 0) (hWf : ∀ c, Wf c ≠ 0) (hWJ : ∀ x, WJ x ≠ 0)
    (hWJs : ∀ x, WJs x ≠ 0) (hWK : ∀ y, WK y ≠ 0) (hWKs : ∀ y, WKs y ≠ 0)
    {q bP bQ eJ eK c₃ d₂ s₄ D₂ : ℝ≥0}
    (hK : Matrix.IsKernelBounded ρ' pB pB μB μB W Wf W Wf
      (Matrix.measuredKernelOf μB (fderiv 𝕜 C (A - h (D A)) ∘L h)) q) (hq : q < 1)
    (hP : Matrix.IsKernelBounded ρ pF pF μF μF WJs WJ WJs WJ
      (Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A)) bP)
    (hQ : Matrix.IsKernelBounded ρ pF pF μF μF WK WKs WK WKs
      (Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A)) bQ)
    (hEJ : Matrix.IsKernelBounded ρ pF pF μF μF WJs WJ WJs WJ
      (Matrix.measuredKernelOf μF (h ∘L fderiv 𝕜 (fderiv 𝕜 D) A Z)) eJ)
    (hEK : Matrix.IsKernelBounded ρ pF pF μF μF WK WKs WK WKs
      (Matrix.measuredKernelOf μF (h ∘L fderiv 𝕜 (fderiv 𝕜 D) A Z)) eK)
    (hT₃ : Matrix.IsContractBounded ρ pF pF μB μF μF Wf WJ WJs WK WKs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (A - h (D A))
        ((1 - h ∘L fderiv 𝕜 D A) Z)).flip) c₃)
    (hT₂ : Matrix.IsContractBounded ρ pF pF μB μF μF Wf WJ WJs WK WKs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A))).flip) d₂)
    (hS : Matrix.IsKernelBounded ρ' pB pB μB μB W Wf W Wf (Matrix.measuredKernelOf μB
      (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A)) ((1 - h ∘L fderiv 𝕜 D A) Z) ∘L h)) s₄)
    (hT : Matrix.IsContractBounded ρ pF pF μB μF μF Wf WJ WJs WK WKs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) A).flip) D₂) :
    Matrix.IsContractBounded ρ pF pF μB μF μF Wf WJ WJs WK WKs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) A Z).flip)
      (1 / (1 - q) * (bP * c₃ * bQ + bP * d₂ * eK + eJ * d₂ * bQ + s₄ * D₂)) :=
  Matrix.IsContractBounded.of_measuredMul_one_add_eq hρ' hμB hW hWf hK hq
    ((((hT₃.measuredMul_kronecker hρ hWJ hWJs hWK hWKs hP hQ).sub
      (hT₂.measuredMul_kronecker hρ hWJ hWJs hWK hWKs hP hEK)).sub
      (hT₂.measuredMul_kronecker hρ hWJ hWJs hWK hWKs hEJ hQ)).sub
      (hT.measuredMul_left hρ' hWf hS))
    (measuredMul_one_add_measuredKernelOf₂_flip_fderiv_fderiv_fderiv_linearizingChange h hs hD
      hfix hC hD₂ hC₂ hA hD₃ hC₃ Z hμF hμB)

/-- **The second derivative at a fixed first input as an identity of kernels** (research note
rs103 (4.1) with the first input fixed): from `D″ZW + C′(B′) h D″ZW = C″(B′)(P′Z)(P′W)`
(`fderiv_fderiv_linearizingChange_apply`), with `K = K(C′(B′) h)` and `P′ = 1 - h D′(B)`,
`(𝟙 + K) ⋆ K(D″(B) Z) = K(C″(B′)(P′Z)) ⋆ K(P′)`. -/
theorem measuredMul_one_add_measuredKernelOf_fderiv_fderiv_linearizingChange_apply
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) {C D : (F → 𝕜) → (B → 𝕜)} {s : Set (F → 𝕜)} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A))) {A : F → 𝕜} (hA : A ∈ s)
    (hD₂ : DifferentiableAt 𝕜 (fderiv 𝕜 D) A)
    (hC₂ : DifferentiableAt 𝕜 (fderiv 𝕜 C) (A - h (D A))) (Z : F → 𝕜) {μF : F → ℝ}
    {μB : B → ℝ} (hμF : ∀ x, μF x ≠ 0) (hμB : ∀ c, μB c ≠ 0) :
    Matrix.measuredMul μB
        (Matrix.measuredOne μB + Matrix.measuredKernelOf μB (fderiv 𝕜 C (A - h (D A)) ∘L h))
        (Matrix.measuredKernelOf μF (fderiv 𝕜 (fderiv 𝕜 D) A Z)) =
      Matrix.measuredMul μF
        (Matrix.measuredKernelOf μF
          (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A)) ((1 - h ∘L fderiv 𝕜 D A) Z)))
        (Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A)) := by
  have e : (1 + fderiv 𝕜 C (A - h (D A)) ∘L h) ∘L fderiv 𝕜 (fderiv 𝕜 D) A Z =
      fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A)) ((1 - h ∘L fderiv 𝕜 D A) Z) ∘L
        (1 - h ∘L fderiv 𝕜 D A) := by
    ext1 W
    exact fderiv_fderiv_linearizingChange_apply h hs hD hfix hC hA hD₂ hC₂ Z W
  have hK := congrArg (Matrix.measuredKernelOf μF) e
  rw [Matrix.measuredKernelOf_comp hμB, Matrix.measuredKernelOf_add,
    ContinuousLinearMap.one_def, Matrix.measuredKernelOf_id] at hK
  exact hK.trans (Matrix.measuredKernelOf_comp hμF _ _)

/-- **The kernel of the second derivative at a fixed first input** (the input-contracted bound of
`D″`, by the `D₂`-type reduction of rs103 §9 (3) in the two-sided norm): with
`(𝟙 + K) ⋆ K(D″(B) Z) = K(C″(B′)(P′Z)) ⋆ K(P′)`
(`measuredMul_one_add_measuredKernelOf_fderiv_fderiv_linearizingChange_apply`), if `K` is two-sided
bounded by `q < 1`, `K(P′)` by `b_P` and `K(C″(B′)(P′Z))` by `c_Z`, then `K(D″(B) Z)` is two-sided
bounded by `(1 - q)⁻¹ c_Z b_P` (`Matrix.IsKernelBounded.of_measuredMul_one_add_eq`). -/
theorem isKernelBounded_measuredKernelOf_fderiv_fderiv_linearizingChange_apply
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) {C D : (F → 𝕜) → (B → 𝕜)} {s : Set (F → 𝕜)} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A))) {A : F → 𝕜} (hA : A ∈ s)
    (hD₂ : DifferentiableAt 𝕜 (fderiv 𝕜 D) A)
    (hC₂ : DifferentiableAt 𝕜 (fderiv 𝕜 C) (A - h (D A))) (Z : F → 𝕜) {μF : F → ℝ}
    {μB : B → ℝ} (hμF : ∀ x, μF x ≠ 0) (hμB : ∀ c, μB c ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {pF : F → P} {pB : B → P} {WF WFs : F → ℝ} {WB WBs : B → ℝ} (hWF : ∀ x, WF x ≠ 0)
    (hWFs : ∀ x, WFs x ≠ 0) (hWB : ∀ c, WB c ≠ 0) (hWBs : ∀ c, WBs c ≠ 0) {q bP cZ : ℝ≥0}
    (hK : Matrix.IsKernelBounded ρ pB pB μB μB WB WBs WB WBs
      (Matrix.measuredKernelOf μB (fderiv 𝕜 C (A - h (D A)) ∘L h)) q) (hq : q < 1)
    (hP : Matrix.IsKernelBounded ρ pF pF μF μF WF WFs WF WFs
      (Matrix.measuredKernelOf μF (1 - h ∘L fderiv 𝕜 D A)) bP)
    (hCZ : Matrix.IsKernelBounded ρ pB pF μB μF WB WBs WF WFs (Matrix.measuredKernelOf μF
      (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A)) ((1 - h ∘L fderiv 𝕜 D A) Z))) cZ) :
    Matrix.IsKernelBounded ρ pB pF μB μF WB WBs WF WFs
      (Matrix.measuredKernelOf μF (fderiv 𝕜 (fderiv 𝕜 D) A Z)) (1 / (1 - q) * (cZ * bP)) :=
  Matrix.IsKernelBounded.of_measuredMul_one_add_eq hρ hμB hWB hWBs hK hq
    (hCZ.mul hρ hWF hWFs hP)
    (measuredMul_one_add_measuredKernelOf_fderiv_fderiv_linearizingChange_apply h hs hD hfix hC
      hA hD₂ hC₂ Z hμF hμB)

omit [DecidableEq B] in
/-- **The kernel of `C″(B′)(P′Z)`** from the input-contracted bound of `C″` (the rotated kernel
of `K(C″(B′)ᵀ)` bounded for contractions of its output by `c₂`,
`Matrix.isKernelBounded_measuredKernelOf_apply`) and the field `P′Z`: if `K(P′)` is two-sided
bounded by `b_P` and `W_F ‖Z‖ ≤ a`, then `K(C″(B′)(P′Z))` is two-sided bounded by `b_P a c₂`. -/
theorem isKernelBounded_measuredKernelOf_fderiv_fderiv_apply_one_sub_comp
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) (C₂ : (F → 𝕜) →L[𝕜] (F → 𝕜) →L[𝕜] (B → 𝕜))
    (D₁ : (F → 𝕜) →L[𝕜] (B → 𝕜)) (Z : F → 𝕜) {μF : F → ℝ} {μB : B → ℝ}
    (hμF : ∀ x, μF x ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) {pF : F → P} {pB : B → P} {WF WFs : F → ℝ}
    {WB WBs : B → ℝ} (hWF : ∀ x, 0 < WF x) {bP c₂ a : ℝ≥0}
    (hP : Matrix.IsKernelBounded ρ pF pF μF μF WF WFs WF WFs
      (Matrix.measuredKernelOf μF (1 - h ∘L D₁)) bP)
    (hT₂' : Matrix.IsContractBounded ρ pB pF μF μB μF WF WB WBs WF WFs
      (Matrix.of fun y (z : B × F) ↦ Matrix.measuredKernelOf₂ μF μF C₂.flip z.1 (z.2, y)) c₂)
    (hZ : ∀ x, WF x * ‖Z x‖ ≤ a) :
    Matrix.IsKernelBounded ρ pB pF μB μF WB WBs WF WFs
      (Matrix.measuredKernelOf μF (C₂ ((1 - h ∘L D₁) Z))) (bP * a * c₂) := by
  refine Matrix.isKernelBounded_measuredKernelOf_apply hμF C₂ hT₂' hWF fun y ↦ ?_
  have := hP.mul_norm_apply_le hρ hμF hWF a.2 (by exact_mod_cast hZ) y
  rwa [abs_of_pos (hWF y)] at this

/-- **The bound of the third derivative of the linearising change at a fixed first input, from
the bounds of `C′`, `h`, `C″`, `C‴`** (research note rs103 (4.4) `u_*`, in the two-marked-leg
contraction norm (6.3), at the normalizers of `Matrix.isKernelBounded_remainderHessian`: fine
`W_F`, `W_F⋆`, coarse `W_B`, `W_B⋆`, one rate `ρ ≥ 0`). Let the kernels of `C′(B′)` and `h` be
two-sided bounded by `c`, `b` with `q = c b < 1`, the three-index kernel of `C″(B′)ᵀ` bounded for
contractions of its output by `d₂` and of its input by `c₂` (the rotated kernel), that of
`(C‴(B′)(P′Z))ᵀ` for contractions of its output by `c₃`, and `W_F ‖Z‖ ≤ a`. With
`b_P = 1 + b d₁`, `d₁ = (1 - q)⁻¹ c`, `c_Z = b_P a c₂`, `e = b (1 - q)⁻¹ c_Z b_P`,
`D₂ = (1 - q)⁻¹ b_P d₂ b_P`, the three-index kernel of `(D‴(B) Z)ᵀ` is bounded for contractions
of its output by `(1 - q)⁻¹ (b_P c₃ b_P + b_P d₂ e + e d₂ b_P + c_Z b D₂)`: `e` bounds
`K(h D″(B) Z)` (`isKernelBounded_measuredKernelOf_fderiv_fderiv_linearizingChange_apply`) and
`c_Z b` bounds `K(C″(B′)(P′Z) h)`. These constants are ours. Auxiliary toward T. Bałaban,
CMP 102 (1985), 277, (189); NOT the source statement: `c`, `b`, `d₂`, `c₂`, `c₃` on the source
objects are owed (Divergences row CMP102b-P4-C4). -/
theorem isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_fderiv_linearizingChange_of_le
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) {C D : (F → 𝕜) → (B → 𝕜)} {s : Set (F → 𝕜)} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A)))
    (hD₂ : ∀ A ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 D) A)
    (hC₂ : ∀ A ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 C) (A - h (D A))) {A : F → 𝕜} (hA : A ∈ s)
    (hD₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) A)
    (hC₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (A - h (D A))) (Z : F → 𝕜)
    {μF : F → ℝ} {μB : B → ℝ} (hμF : ∀ x, μF x ≠ 0) (hμB : ∀ c, μB c ≠ 0) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {pF : F → P} {pB : B → P} {WF WFs : F → ℝ} {WB WBs : B → ℝ}
    (hWF : ∀ x, 0 < WF x) (hWFs : ∀ x, WFs x ≠ 0) (hWB : ∀ c, WB c ≠ 0)
    (hWBs : ∀ c, WBs c ≠ 0) {c b d₂ c₂ c₃ a : ℝ≥0}
    (hC' : Matrix.IsKernelBounded ρ pB pF μB μF WB WBs WF WFs
      (Matrix.measuredKernelOf μF (fderiv 𝕜 C (A - h (D A)))) c)
    (hh : Matrix.IsKernelBounded ρ pF pB μF μB WF WFs WB WBs (Matrix.measuredKernelOf μB h) b)
    (hq : c * b < 1)
    (hT₂ : Matrix.IsContractBounded ρ pF pF μB μF μF WBs WFs WF WF WFs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A))).flip) d₂)
    (hT₂' : Matrix.IsContractBounded ρ pB pF μF μB μF WF WB WBs WF WFs
      (Matrix.of fun y (z : B × F) ↦ Matrix.measuredKernelOf₂ μF μF
        (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A))).flip z.1 (z.2, y)) c₂)
    (hT₃ : Matrix.IsContractBounded ρ pF pF μB μF μF WBs WFs WF WF WFs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (A - h (D A))
        ((1 - h ∘L fderiv 𝕜 D A) Z)).flip) c₃)
    (hZ : ∀ x, WF x * ‖Z x‖ ≤ a) :
    Matrix.IsContractBounded ρ pF pF μB μF μF WBs WFs WF WF WFs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) A Z).flip)
      (let q := c * b
       let bP := 1 + b * (1 / (1 - q) * c)
       let cZ := bP * a * c₂
       let e := b * (1 / (1 - q) * (cZ * bP))
       1 / (1 - q) * (bP * c₃ * bP + bP * d₂ * e + e * d₂ * bP +
         cZ * b * (1 / (1 - q) * (bP * d₂ * bP)))) := by
  have hWF' : ∀ x, WF x ≠ 0 := fun x ↦ (hWF x).ne'
  have hD' := isKernelBounded_measuredKernelOf_fderiv_linearizingChange h hs hD hfix hA
    (hC A hA) hρ hμF hμB hWF' hWFs hWB hWBs hC' hh hq
  have hP := Matrix.isKernelBounded_measuredKernelOf_one_sub_comp hρ hμF hμB hWF' hWFs hWB hWBs
    hh hD'
  have hK : Matrix.IsKernelBounded ρ pB pB μB μB WB WBs WB WBs
      (Matrix.measuredKernelOf μB (fderiv 𝕜 C (A - h (D A)) ∘L h)) (c * b) := by
    rw [Matrix.measuredKernelOf_comp hμF]
    exact hC'.mul hρ hWF' hWFs hh
  have hCZ := isKernelBounded_measuredKernelOf_fderiv_fderiv_apply_one_sub_comp h
    (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A))) (fderiv 𝕜 D A) Z hμF hρ hWF hP hT₂' hZ
  have hDZ := isKernelBounded_measuredKernelOf_fderiv_fderiv_linearizingChange_apply h hs hD
    hfix hC hA (hD₂ A hA) (hC₂ A hA) Z hμF hμB hρ hWF' hWFs hWB hWBs hK hq hP hCZ
  have hE : Matrix.IsKernelBounded ρ pF pF μF μF WF WFs WF WFs
      (Matrix.measuredKernelOf μF (h ∘L fderiv 𝕜 (fderiv 𝕜 D) A Z))
      (b * (1 / (1 - c * b) * ((1 + b * (1 / (1 - c * b) * c)) * a * c₂ *
        (1 + b * (1 / (1 - c * b) * c))))) := by
    rw [Matrix.measuredKernelOf_comp hμB]
    exact hh.mul hρ hWB hWBs hDZ
  have hS : Matrix.IsKernelBounded ρ pB pB μB μB WB WBs WB WBs (Matrix.measuredKernelOf μB
      (fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A)) ((1 - h ∘L fderiv 𝕜 D A) Z) ∘L h))
      ((1 + b * (1 / (1 - c * b) * c)) * a * c₂ * b) := by
    rw [Matrix.measuredKernelOf_comp hμF]
    exact hCZ.mul hρ hWF' hWFs hh
  have hT := isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange_of_le h hs
    hD hfix hC hA (hD₂ A hA) (hC₂ A hA) hμF hμB hρ hWF' hWFs hWB hWBs hC' hh hq hT₂
  exact isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_fderiv_linearizingChange h hs hD
    hfix hC hD₂ hC₂ hA hD₃ hC₃ Z hμF hμB hρ hρ hWB hWBs hWFs hWF' hWF' hWFs hK hq hP hP hE hE hT₃
    hT₂ hS hT

/-- **The remainder tensor of the linearising change from the bounds of `C′`, `h`, `C″`, `C‴`**
(research note rs103 (6.4)–(6.5): the bound `D₃ r` of `t₃ = d″(x) - C″(0)`, in the
two-marked-leg contraction norm (6.3), at the normalizers of
`Matrix.isKernelBounded_remainderHessian`). At a flat point (`D 0 = 0`, `C′(0) = 0`), let along the
segment `t A`, `t ∈ [0, 1]`, inside the domain, the kernels of `C′(B′_t)` and `h` be two-sided
bounded by `c`, `b` with `q = c b < 1`, the three-index kernel of `C″(B′_t)ᵀ` bounded for
contractions of its output by `d₂` and of its input by `c₂`, that of `(C‴(B′_t)(P′_t A))ᵀ` for
contractions of its output by `c₃′ a`, where `W_F ‖A‖ ≤ a`. Then `K(D″(A)ᵀ) - K(C″(0)ᵀ)` is
bounded for contractions of its output by `D₃ a`, with `b_P = 1 + b (1 - q)⁻¹ c`, `c_Z = b_P c₂`,
`e = b (1 - q)⁻¹ c_Z b_P` and
`D₃ = (1 - q)⁻¹ (b_P c₃′ b_P + b_P d₂ e + e d₂ b_P + c_Z b (1 - q)⁻¹ b_P d₂ b_P)`
(`isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_fderiv_linearizingChange_of_le` at
`Z = A` and `isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange_sub`). The
constants are ours. Auxiliary toward T. Bałaban, CMP 102 (1985), 277, (189); NOT the source
statement: `c`, `b`, `d₂`, `c₂`, `c₃′` on the source objects are owed (Divergences row
CMP102b-P4-C4). -/
theorem isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange_sub_of_le
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) {C D : (F → 𝕜) → (B → 𝕜)} {s : Set (F → 𝕜)} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A)))
    (hD₂ : ∀ A ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 D) A)
    (hC₂ : ∀ A ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 C) (A - h (D A))) (h0 : (0 : F → 𝕜) ∈ s)
    (hD0 : D 0 = 0) (hC0 : fderiv 𝕜 C 0 = 0) {A : F → 𝕜}
    (hAs : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : 𝕜) • A ∈ s)
    (hD₃ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) ((t : 𝕜) • A))
    (hC₃ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 C))
      ((t : 𝕜) • A - h (D ((t : 𝕜) • A))))
    {μF : F → ℝ} {μB : B → ℝ} (hμF : ∀ x, μF x ≠ 0) (hμB : ∀ c, μB c ≠ 0) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {pF : F → P} {pB : B → P} {WF WFs : F → ℝ} {WB WBs : B → ℝ}
    (hWF : ∀ x, 0 < WF x) (hWFs : ∀ x, WFs x ≠ 0) (hWB : ∀ c, WB c ≠ 0)
    (hWBs : ∀ c, WBs c ≠ 0) {c b d₂ c₂ c₃ a : ℝ≥0}
    (hC' : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.IsKernelBounded ρ pB pF μB μF WB WBs WF WFs
      (Matrix.measuredKernelOf μF (fderiv 𝕜 C ((t : 𝕜) • A - h (D ((t : 𝕜) • A))))) c)
    (hh : Matrix.IsKernelBounded ρ pF pB μF μB WF WFs WB WBs (Matrix.measuredKernelOf μB h) b)
    (hq : c * b < 1)
    (hT₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.IsContractBounded ρ pF pF μB μF μF WBs WFs WF WF WFs
      (Matrix.measuredKernelOf₂ μF μF
        (fderiv 𝕜 (fderiv 𝕜 C) ((t : 𝕜) • A - h (D ((t : 𝕜) • A)))).flip) d₂)
    (hT₂' : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.IsContractBounded ρ pB pF μF μB μF WF WB WBs WF WFs
      (Matrix.of fun y (z : B × F) ↦ Matrix.measuredKernelOf₂ μF μF
        (fderiv 𝕜 (fderiv 𝕜 C) ((t : 𝕜) • A - h (D ((t : 𝕜) • A)))).flip z.1 (z.2, y)) c₂)
    (hT₃ : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.IsContractBounded ρ pF pF μB μF μF WBs WFs WF WF WFs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 C))
        ((t : 𝕜) • A - h (D ((t : 𝕜) • A)))
        ((1 - h ∘L fderiv 𝕜 D ((t : 𝕜) • A)) A)).flip) (c₃ * a))
    (hA : ∀ x, WF x * ‖A x‖ ≤ a) :
    Matrix.IsContractBounded ρ pF pF μB μF μF WBs WFs WF WF WFs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) A).flip -
        Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 C) 0).flip)
      ((let q := c * b
        let bP := 1 + b * (1 / (1 - q) * c)
        let cZ := bP * c₂
        let e := b * (1 / (1 - q) * (cZ * bP))
        1 / (1 - q) * (bP * c₃ * bP + bP * d₂ * e + e * d₂ * bP +
          cZ * b * (1 / (1 - q) * (bP * d₂ * bP)))) * a) := by
  have hD₂0 : DifferentiableAt 𝕜 (fderiv 𝕜 D) 0 := hD₂ 0 h0
  have hC₂0 : DifferentiableAt 𝕜 (fderiv 𝕜 C) 0 := by
    simpa [hD0] using hC₂ 0 h0
  refine isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange_sub h hs hD
    hfix hC h0 hD₂0 hC₂0 hD0 hC0 hD₃ fun t ht ↦ ?_
  have key := isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_fderiv_linearizingChange_of_le
    h hs hD hfix hC hD₂ hC₂ (hAs t ht) (hD₃ t ht) (hC₃ t ht) A hμF hμB hρ hWF hWFs hWB hWBs
    (hC' t ht) hh hq (hT₂ t ht) (hT₂' t ht) (hT₃ t ht) hA
  convert key using 1
  simp only []
  rw [← NNReal.coe_inj]
  push_cast
  ring

end SecondKernel

/-! ### The Hessian kernel of the action after the linearising change -/

section Hessian

open scoped NNReal

variable {𝕜 F B P : Type*} [RCLike 𝕜] [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B]
  [PseudoMetricSpace P]

omit [Fintype F] [Fintype B] [DecidableEq B] [PseudoMetricSpace P] in
/-- **The kernel family of a differentiable family of maps** is differentiable, with the kernels
of the derivative as derivative: `B ↦ K(Φ(B))` has derivative `h ↦ K(Φ′ h)`. -/
theorem hasFDerivAt_measuredKernelOf [Finite F] [Finite B] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (μ : F → ℝ) {Φ : E → (F → 𝕜) →L[𝕜] (B → 𝕜)}
    {Φ' : E →L[𝕜] ((F → 𝕜) →L[𝕜] (B → 𝕜))} {A : E} (hΦ : HasFDerivAt Φ Φ' A) :
    ∃ L : E →L[𝕜] (B → F → 𝕜),
      HasFDerivAt (fun B' ↦ (Matrix.measuredKernelOf μ (Φ B') : B → F → 𝕜)) L A ∧
        ∀ v, Matrix.of (L v) = Matrix.measuredKernelOf μ (Φ' v) := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite B
  have hc : ∀ (c : B) (z : F), ∃ Lcz : E →L[𝕜] 𝕜,
      HasFDerivAt (fun B' ↦ Matrix.measuredKernelOf μ (Φ B') c z) Lcz A ∧
        ∀ v, Lcz v = (μ z)⁻¹ • Φ' v (Pi.single z 1) c := by
    intro c z
    have h1 := hΦ.clm_apply (hasFDerivAt_const (Pi.single z (1 : 𝕜)) A)
    have h2 := (hasFDerivAt_pi'.1 h1 c).const_smul (μ z)⁻¹
    refine ⟨_, h2, fun v ↦ ?_⟩
    simp
  choose L hL hLe using hc
  refine ⟨ContinuousLinearMap.pi fun c ↦ ContinuousLinearMap.pi (L c),
    hasFDerivAt_pi'.2 fun c ↦ hasFDerivAt_pi'.2 fun z ↦ by simpa using hL c z, fun v ↦ ?_⟩
  ext c z
  simp [hLe, Matrix.measuredKernelOf_apply]

omit [PseudoMetricSpace P] in
/-- **The Hessian of the action after a change with a second derivative**
(`Matrix.hasFDerivAt_remainderGradient` at the measured kernels of `D′(B)` and of the remainder
`D_r′(B) = D′(B) - C₂₀ B`, `C₂₀` a fixed bilinear map: `D_r(B) = D(B) - ½ C₂₀(B, B)` for
symmetric `C₂₀`): if `D` and `D′` are differentiable at `A`, the gradient
`B ↦ G(B)` (`Matrix.remainderGradient`) has at `A` the derivative of kernel
`Matrix.remainderHessian` with `T = K(D″(A)ᵀ)` and `T_r = K(D″(A)ᵀ) - K(C₂₀ᵀ)`
(`Matrix.measuredKernelOf_apply_eq_contractKernel`, `hasFDerivAt_measuredKernelOf`). -/
theorem hasFDerivAt_remainderGradient_measuredKernelOf (μF : F → ℝ) (hμF : ∀ x, μF x ≠ 0)
    (μB : B → ℝ) (Hk Ek : Matrix F B 𝕜) (Fk : Matrix B B 𝕜) (J : F → 𝕜)
    {D : (F → 𝕜) → (B → 𝕜)} {A : F → 𝕜} (hD₁ : DifferentiableAt 𝕜 D A)
    (hD₂ : DifferentiableAt 𝕜 (fderiv 𝕜 D) A) (C₂₀ : (F → 𝕜) →L[𝕜] (F → 𝕜) →L[𝕜] (B → 𝕜))
    {g₀ : (F → 𝕜) → F → 𝕜} {G₂ : Matrix F F 𝕜}
    (hg₀ : HasFDerivAt g₀ (Matrix.measuredApplyCLM μF G₂) A) :
    HasFDerivAt (fun B' ↦ Matrix.remainderGradient μF μB Hk Ek Fk
        (Matrix.measuredKernelOf μF (fderiv 𝕜 D B'))
        (Matrix.measuredKernelOf μF (fderiv 𝕜 D B' - C₂₀ B')) J B' (g₀ B') (D B'))
      (Matrix.measuredApplyCLM μF (Matrix.remainderHessian μF μB Hk Ek Fk
        (Matrix.measuredKernelOf μF (fderiv 𝕜 D A))
        (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) A).flip)
        (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) A).flip -
          Matrix.measuredKernelOf₂ μF μF C₂₀.flip) J A (g₀ A) G₂ (D A))) A := by
  obtain ⟨Lk, hLk, eLk⟩ := hasFDerivAt_measuredKernelOf μF hD₂.hasFDerivAt
  obtain ⟨Lr, hLr, eLr⟩ := hasFDerivAt_measuredKernelOf μF
    (hD₂.hasFDerivAt.sub C₂₀.hasFDerivAt)
  have hDA : HasFDerivAt D (Matrix.measuredApplyCLM μF
      (Matrix.of (Matrix.measuredKernelOf μF (fderiv 𝕜 D A)))) A := by
    convert hD₁.hasFDerivAt using 1
    ext1 q
    rw [Matrix.measuredApplyCLM_apply]
    exact Matrix.measuredApply_measuredKernelOf hμF _ q
  refine Matrix.hasFDerivAt_remainderGradient μF μB Hk Ek Fk J hDA hLk (fun v ↦ ?_) hLr
    (fun v ↦ ?_) hg₀
  · rw [eLk, Matrix.measuredKernelOf_apply_eq_contractKernel hμF]
  · rw [eLr, _root_.sub_apply, Matrix.measuredKernelOf_sub,
      Matrix.measuredKernelOf_apply_eq_contractKernel hμF,
      Matrix.measuredKernelOf_apply_eq_contractKernel hμF]
    ext c x
    simp [Matrix.contractKernel, sub_mul, Finset.sum_sub_distrib, smul_sub]

/-- **The Hessian kernel of the action after the linearising change, at radius `r`** (research
note rs103 (6.4)–(6.7) with `T = K(D″(A)ᵀ)` and `T_r = K(D″(A)ᵀ) - K(C″(0)ᵀ)` supplied by the
linearising change; auxiliary toward T. Bałaban, CMP 102 (1985), 277, (189), NOT the source
statement). At a flat point (`D 0 = 0`, `C′(0) = 0`), with `H = h` (the kernel of the minimiser
in `P(A) = A - h D(A)`), let along the segment `t A`, `t ∈ [0, 1]`, inside the domain, the kernels
of `C′(B′_t)` and `h` be two-sided bounded by `c₁ r` and `b` (`q = c₁ r b < 1`), the three-index
kernel of `C″(B′_t)ᵀ` bounded for contractions of its output by `d₂` and of its input by `c₂`,
that of `(C‴(B′_t)(P′_t A))ᵀ` for contractions of its output by `c₃ r`, and let
`W_F ‖A‖ ≤ r`, `W_F⋆ ‖J‖ ≤ α`, `W_B ‖D(A)‖ ≤ A_D r²`, `W_F⋆ ‖g₀(A)‖ ≤ N r²`, the kernels of `E`,
`F`, `G₂` two-sided bounded by `b_E`, `b_F`, `P₀ r`. Then the Hessian kernel
(`hasFDerivAt_remainderGradient_measuredKernelOf` at `C₂₀ = C″(0)`) is two-sided bounded by
`r (C₀ + C₁ r)`, `C₀ = b α D₃ + 2 b_E B + b_E D₂ + P₀`,
`C₁ = b_F (A_D D₂ + B²) + b N D₂ + b B P₀`, with `B = (1 - q)⁻¹ c₁` (the kernel of `D′(A)` is
bounded by `B r`, `isKernelBounded_measuredKernelOf_fderiv_linearizingChange`), `D₂`
(`isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange_of_le`) and `D₃`
(`isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange_sub_of_le`) as in the
statement (`Matrix.isKernelBounded_remainderHessian_mul_add`). The constants are ours; `c₁`, `b`,
`d₂`, `c₂`, `c₃`, `b_E`, `b_F`, `P₀`, `A_D`, `N` on the source objects are owed (Divergences
row CMP102b-P4-C4). -/
theorem isKernelBounded_remainderHessian_linearizingChange
    (h : (B → 𝕜) →L[𝕜] (F → 𝕜)) {C D : (F → 𝕜) → (B → 𝕜)} {s : Set (F → 𝕜)} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    (hC : ∀ A ∈ s, DifferentiableAt 𝕜 C (A - h (D A)))
    (hD₂ : ∀ A ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 D) A)
    (hC₂ : ∀ A ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 C) (A - h (D A))) (h0 : (0 : F → 𝕜) ∈ s)
    (hD0 : D 0 = 0) (hC0 : fderiv 𝕜 C 0 = 0) {A : F → 𝕜}
    (hAs : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : 𝕜) • A ∈ s)
    (hD₃ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) ((t : 𝕜) • A))
    (hC₃ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 C))
      ((t : 𝕜) • A - h (D ((t : 𝕜) • A))))
    {μF : F → ℝ} {μB : B → ℝ} (hμF : ∀ x, μF x ≠ 0) (hμB : ∀ c, μB c ≠ 0) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {pF : F → P} {pB : B → P} {WF WFs : F → ℝ} {WB WBs : B → ℝ}
    (hWF : ∀ x, 0 < WF x) (hWFs : ∀ x, 0 < WFs x) (hWB : ∀ c, 0 < WB c)
    (hWBs : ∀ c, 0 < WBs c) {Ek : Matrix F B 𝕜} {Fk : Matrix B B 𝕜} {G₂ : Matrix F F 𝕜}
    {r b c₁ d₂ c₂ c₃ bE bF α P₀ Ad Nd : ℝ≥0}
    (hC' : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.IsKernelBounded ρ pB pF μB μF WB WBs WF WFs
      (Matrix.measuredKernelOf μF (fderiv 𝕜 C ((t : 𝕜) • A - h (D ((t : 𝕜) • A))))) (c₁ * r))
    (hh : Matrix.IsKernelBounded ρ pF pB μF μB WF WFs WB WBs (Matrix.measuredKernelOf μB h) b)
    (hq : c₁ * r * b < 1)
    (hT₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.IsContractBounded ρ pF pF μB μF μF WBs WFs WF WF WFs
      (Matrix.measuredKernelOf₂ μF μF
        (fderiv 𝕜 (fderiv 𝕜 C) ((t : 𝕜) • A - h (D ((t : 𝕜) • A)))).flip) d₂)
    (hT₂' : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.IsContractBounded ρ pB pF μF μB μF WF WB WBs WF WFs
      (Matrix.of fun y (z : B × F) ↦ Matrix.measuredKernelOf₂ μF μF
        (fderiv 𝕜 (fderiv 𝕜 C) ((t : 𝕜) • A - h (D ((t : 𝕜) • A)))).flip z.1 (z.2, y)) c₂)
    (hT₃ : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.IsContractBounded ρ pF pF μB μF μF WBs WFs WF WF WFs
      (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 C))
        ((t : 𝕜) • A - h (D ((t : 𝕜) • A)))
        ((1 - h ∘L fderiv 𝕜 D ((t : 𝕜) • A)) A)).flip) (c₃ * r))
    (hE : Matrix.IsKernelBounded ρ pF pB μF μB WFs WF WB WBs Ek bE)
    (hF : Matrix.IsKernelBounded ρ pB pB μB μB WBs WB WB WBs Fk bF)
    (hG₂ : Matrix.IsKernelBounded ρ pF pF μF μF WFs WF WF WFs G₂ (P₀ * r)) {J g : F → 𝕜}
    (hJ : ∀ x, WFs x * ‖J x‖ ≤ α) (hA : ∀ x, WF x * ‖A x‖ ≤ r)
    (hDv : ∀ c, WB c * ‖D A c‖ ≤ Ad * r ^ 2) (hg : ∀ x, WFs x * ‖g x‖ ≤ Nd * r ^ 2) :
    Matrix.IsKernelBounded ρ pF pF μF μF WFs WF WF WFs
      (Matrix.remainderHessian μF μB (Matrix.measuredKernelOf μB h) Ek Fk
        (Matrix.measuredKernelOf μF (fderiv 𝕜 D A))
        (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) A).flip)
        (Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 D) A).flip -
          Matrix.measuredKernelOf₂ μF μF (fderiv 𝕜 (fderiv 𝕜 C) 0).flip) J A g G₂ (D A))
      (let q := c₁ * r * b
       let Bd := 1 / (1 - q) * c₁
       let bP := 1 + b * (1 / (1 - q) * (c₁ * r))
       let D₂ := 1 / (1 - q) * (bP * d₂ * bP)
       let e := b * (1 / (1 - q) * (bP * c₂ * bP))
       let D₃ := 1 / (1 - q) * (bP * c₃ * bP + bP * d₂ * e + e * d₂ * bP + bP * c₂ * b * D₂)
       r * ((b * α * D₃ + 2 * bE * Bd + bE * D₂ + P₀) +
         (bF * (Ad * D₂ + Bd ^ 2) + b * Nd * D₂ + b * Bd * P₀) * r)) := by
  have hWF' : ∀ x, WF x ≠ 0 := fun x ↦ (hWF x).ne'
  have hWFs' : ∀ x, WFs x ≠ 0 := fun x ↦ (hWFs x).ne'
  have hWB' : ∀ c, WB c ≠ 0 := fun c ↦ (hWB c).ne'
  have hWBs' : ∀ c, WBs c ≠ 0 := fun c ↦ (hWBs c).ne'
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e1 : ((1 : ℝ) : 𝕜) • A = A := by rw [RCLike.ofReal_one, one_smul]
  have hA1 : A ∈ s := e1 ▸ hAs 1 h1
  have hC'1 := hC' 1 h1
  rw [e1] at hC'1
  have hT₂1 := hT₂ 1 h1
  rw [e1] at hT₂1
  have hD' := isKernelBounded_measuredKernelOf_fderiv_linearizingChange h hs hD hfix hA1
    (hC A hA1) hρ hμF hμB hWF' hWFs' hWB' hWBs' hC'1 hh hq
  have hDr : Matrix.IsKernelBounded ρ pB pF μB μF WB WBs WF WFs
      (Matrix.measuredKernelOf μF (fderiv 𝕜 D A)) (1 / (1 - c₁ * r * b) * c₁ * r) := by
    convert hD' using 1
    ring
  have hT := isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange_of_le h hs
    hD hfix hC hA1 (hD₂ A hA1) (hC₂ A hA1) hμF hμB hρ hWF' hWFs' hWB' hWBs' hC'1 hh hq hT₂1
  have hTr := isContractBounded_measuredKernelOf₂_flip_fderiv_fderiv_linearizingChange_sub_of_le
    h hs hD hfix hC hD₂ hC₂ h0 hD0 hC0 hAs hD₃ hC₃ hμF hμB hρ hWF hWFs' hWB' hWBs' hC' hh hq hT₂
    hT₂' hT₃ hA
  exact Matrix.isKernelBounded_remainderHessian_mul_add hρ hWF hWFs hWB hWBs hh hE hF hDr hT hTr
    hG₂ hJ hA hDv hg

end Hessian
