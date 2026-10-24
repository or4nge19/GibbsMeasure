/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChangeHigher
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

variable {F B P : Type*} [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B]
  [PseudoMetricSpace P]

/-- **The two-sided kernel bound of the derivative of the linearising change** (RS6 (4.8), first
member, in the two-sided norm of RS6 (3.4)): from `(1 + C′(B′) h) D′(B) = C′(B′)`
(`one_add_comp_comp_fderiv_linearizingChange`), if the measured kernels of `C′(B′)` and of `h` are
two-sided bounded by `c` and `b` with `c b < 1`, then the measured kernel of `D′(B)` is two-sided
bounded by `c / (1 - c b)` (`Matrix.IsKernelBounded.of_measuredMul_one_add_eq`). -/
theorem isKernelBounded_measuredKernelOf_fderiv_linearizingChange
    (h : (B → ℂ) →L[ℂ] (F → ℂ)) {C D : (F → ℂ) → (B → ℂ)} {s : Set (F → ℂ)} (hs : IsOpen s)
    (hD : DifferentiableOn ℂ D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A))) {A : F → ℂ}
    (hA : A ∈ s) (hC : DifferentiableAt ℂ C (A - h (D A))) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {pF : F → P} {pB : B → P} {μF : F → ℝ} {μB : B → ℝ} {WF WFs : F → ℝ} {WB WBs : B → ℝ}
    (hμF : ∀ x, μF x ≠ 0) (hμB : ∀ c, μB c ≠ 0) (hWF : ∀ x, WF x ≠ 0) (hWFs : ∀ x, WFs x ≠ 0)
    (hWB : ∀ c, WB c ≠ 0) (hWBs : ∀ c, WBs c ≠ 0) {c b : ℝ≥0}
    (hC' : Matrix.IsKernelBounded ρ pB pF μB μF WB WBs WF WFs
      (Matrix.measuredKernelOf μF (fderiv ℂ C (A - h (D A)))) c)
    (hh : Matrix.IsKernelBounded ρ pF pB μF μB WF WFs WB WBs (Matrix.measuredKernelOf μB h) b)
    (hq : c * b < 1) :
    Matrix.IsKernelBounded ρ pB pF μB μF WB WBs WF WFs
      (Matrix.measuredKernelOf μF (fderiv ℂ D A)) (1 / (1 - c * b) * c) := by
  have e := one_add_comp_comp_fderiv_linearizingChange h hs hD hfix hA hC
  have hK := congrArg (Matrix.measuredKernelOf μF) e
  rw [Matrix.measuredKernelOf_comp hμB, Matrix.measuredKernelOf_add,
    ContinuousLinearMap.one_def, Matrix.measuredKernelOf_id,
    Matrix.measuredKernelOf_comp hμF] at hK
  exact (hC'.mul hρ hWF hWFs hh).of_measuredMul_one_add_eq hρ hμB hWB hWBs hq hC' hK

end TwoSided
