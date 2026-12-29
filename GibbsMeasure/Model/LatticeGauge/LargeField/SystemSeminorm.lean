/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalResponse

/-!
# The solution and forcing seminorms of the fifth system

`YM3/YM3_main.tex` @5d883a6 (YM3), sec:trivial-constrained-system L17984–18019: positions, the
position seminorms `|f|_y`, `|f|_{s;y}`, the solution seminorm `|Ψ|_y` (I-64-3) and the forcing
seminorm `|g|_y` (I-64-4), with the covariant differences of the complex system (L19337–19341: "In
(I-64-3) and the forcing injection use these covariant differences; write `|Ψ|_{𝐔,y}` … The
forcing seminorm (I-64-4) is unchanged").

* `positionSeminorm n pos y`: `|f|_y = max_{position(i) = y} |f(i)|`, `max ∅ = 0` (L17988–17989),
  for a position relation `pos i y` ("the position of `i` is `y`"), `|·|` the matrix operator norm
  (L17935); `scaledSeminorm n pos ξ k y = |f|_{-k;y} = ξ_y^k |f|_y` (`|ξ_y|^k`; every weight of
  (I-64-3), (I-64-4) is `ξ_y^{-s}` with `s ≤ 0`); `scaledSeminorm_weightMul_le` (`|c f| ≤ |f|` for
  `|c| ≤ 1`), `scaledSeminorm_weightMul_le_of_norm_le` (a coefficient of size `B ξ_y^{-m}` lowers
  the weight by `m`) and `scaledSeminorm_le_of_leibniz` (the product rule for a first
  difference).
* `BackgroundSystem.Positions`: the positions of the sites, the bonds, the rows and the bonds with
  an additional direction index, and the scales `ξ_y` of the tops (a top is its own position).
* `BackgroundSystem.solutionSeminorm S P ∇ y`: `|Ψ|_{𝐔,y}` (I-64-3) on `𝒳 = FifthSpace`, `D` the
  system's gradient and `∇` the difference of the bond fields; `solutionSeminorm_le_iff` (the twelve
  entries).
* `BackgroundSystem.forcingSeminorm P y`: `|g|_y` (I-64-4) on `𝓕^{[5]} = 𝒳 × 𝒜`;
  `forcingSeminorm_le_iff` (the nine entries).
* `BackgroundSystem.solutionSeminorm_fifthMul_le`, `BackgroundSystem.forcingSeminorm_fifthMul_le`:
  the multiplication clauses `|cΨ|_y ≤ (1 + ϑ⁻¹)|Ψ|_y`, `|cg|_y ≤ |g|_y` of lem:regular-cutoff
  (L21799–21800, L21896–21898) on the generic system, from `|c| ≤ 1` and the discrete product rules
  of `D` and `∇` at `y` (their region instance: `RegularCutoff`).
* `regionPositions Ω`, `regionBondDifference n Ω U`: the positions of a region sequence (the top of
  a site's cell `sitePosition`, the initial point of a bond `bondPosition`, the position `y_c` of a
  row `IsRowOver`, L17985–17987, I-3-81) with `ξ_y = L^{-i}` at a top of carrier level `i`, and
  the covariant difference of the bond fields (`covariantDifference` of the zero extension,
  L17944–17946); `regionSolutionSeminorm Ω amb P y = |Ψ|_{𝐔,y}` in the background system of `Ω`
  at `P = (𝐔, 𝐉)`, `regionForcingSeminorm Ω y = |g|_y`.

Readings (labelled). (a) `∇A` (L17944–17946: "`∇_ν` is `ξ⁻¹(T_ν - I)` on these extensions, with
its output restricted to the corresponding inner index set"): the output index set of `∇A` is
`{(b, ν) : b an inner bond}`, `A` extended by zero, the position of `(b, ν)` that of `b`
(L17985–17986, "the position of … a bond with an additional direction index, is that of its
initial point"); covariantly `∇_ν A(b) = ξ⁻¹ (Ad 𝐔(⟨b₋, ν⟩) A(b + ξ e_ν) - A(b))` (L19254–19262).
(b) A row has the position `y(c)` of `IsRowOver` (`y_c = c₋` if `c₋ ∈ Λ_q`, else `c₊`); that
`y_c ∈ Λ_q` is I-3-81, owed (Divergences YM3-STEP-PROGRAMME [LOCAL-RESPONSE]) — a row whose `y_c`
were not a top would have no position and would not enter `|ω|_y`, `|f₈|_y`. (c) The weights
`ξ_y^{-s}` are `|ξ_y|^{-s}` (the scales are positive).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator NNReal

namespace LatticeGauge.LargeField

/-! ### Position seminorms -/

section Position

variable (n : Type*) [Fintype n] [DecidableEq n] {α τ : Type*} [Fintype α]

open Classical in
/-- **The position seminorm** `|f|_y = max_{position(i) = y} |f(i)|`, `max ∅ = 0` (YM3
L17988–17989), for the position relation `pos i y` of a finite index set; `|·|` the matrix
operator norm of `𝔤ᶜ` (L17935). -/
noncomputable def positionSeminorm (pos : α → τ → Prop) (y : τ) :
    Seminorm ℂ (α → tracelessSubmodule n) :=
  (univ.filter fun i ↦ pos i y).sup fun i ↦
    (normSeminorm ℂ (tracelessSubmodule n)).comp (LinearMap.proj i)

/-- **The scaled position seminorm** `|f|_{-k;y} = ξ_y^k |f|_y` (YM3 L17988–17989 at `s = -k`). -/
noncomputable def scaledSeminorm (pos : α → τ → Prop) (ξ : τ → ℝ) (k : ℕ) (y : τ) :
    Seminorm ℂ (α → tracelessSubmodule n) :=
  ‖ξ y‖₊ ^ k • positionSeminorm n pos y

variable {n}

/-- An index at `y` is bounded by `|f|_y`. -/
theorem norm_le_positionSeminorm {pos : α → τ → Prop} {y : τ} {i : α} (hi : pos i y)
    (f : α → tracelessSubmodule n) : ‖f i‖ ≤ positionSeminorm n pos y f := by
  classical
  have hmem : i ∈ univ.filter fun i ↦ pos i y := by simp only [mem_filter, mem_univ, true_and, hi]
  exact Seminorm.le_finset_sup_apply (p := fun i ↦
    (normSeminorm ℂ (tracelessSubmodule n)).comp (LinearMap.proj i)) hmem

/-- `|f|_y ≤ C` as soon as every index at `y` is bounded by `C ≥ 0`. -/
theorem positionSeminorm_le {pos : α → τ → Prop} {y : τ} {f : α → tracelessSubmodule n} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, pos i y → ‖f i‖ ≤ C) : positionSeminorm n pos y f ≤ C := by
  classical
  refine Seminorm.finset_sup_apply_le hC fun i hi ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hi
  exact h i hi

theorem positionSeminorm_le_iff {pos : α → τ → Prop} {y : τ} {f : α → tracelessSubmodule n}
    {C : ℝ} (hC : 0 ≤ C) : positionSeminorm n pos y f ≤ C ↔ ∀ i, pos i y → ‖f i‖ ≤ C :=
  ⟨fun h _ hi ↦ (norm_le_positionSeminorm hi f).trans h, positionSeminorm_le hC⟩

theorem scaledSeminorm_apply (pos : α → τ → Prop) (ξ : τ → ℝ) (k : ℕ) (y : τ)
    (f : α → tracelessSubmodule n) :
    scaledSeminorm n pos ξ k y f = |ξ y| ^ k * positionSeminorm n pos y f := by
  rw [scaledSeminorm, smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, coe_nnnorm,
    Real.norm_eq_abs]

/-- An index at `y` is bounded by `|f|_{-k;y}`: `ξ_y^k |f(i)| ≤ |f|_{-k;y}`. -/
theorem norm_le_scaledSeminorm {pos : α → τ → Prop} {ξ : τ → ℝ} {k : ℕ} {y : τ} {i : α}
    (hi : pos i y) (f : α → tracelessSubmodule n) :
    |ξ y| ^ k * ‖f i‖ ≤ scaledSeminorm n pos ξ k y f := by
  rw [scaledSeminorm_apply]
  exact mul_le_mul_of_nonneg_left (norm_le_positionSeminorm hi f) (by positivity)

/-- `|f|_{-k;y} ≤ C` as soon as `ξ_y^k |f(i)| ≤ C` at every index `i` at `y`, `C ≥ 0`. -/
theorem scaledSeminorm_le {pos : α → τ → Prop} {ξ : τ → ℝ} {k : ℕ} {y : τ}
    {f : α → tracelessSubmodule n} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, pos i y → |ξ y| ^ k * ‖f i‖ ≤ C) : scaledSeminorm n pos ξ k y f ≤ C := by
  rw [scaledSeminorm_apply]
  rcases (pow_nonneg (abs_nonneg (ξ y)) k).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact hC
  · rw [← le_div_iff₀' h0]
    exact positionSeminorm_le (div_nonneg hC h0.le) fun i hi ↦ (le_div_iff₀' h0).2 (h i hi)

/-- **Multiplication by a function of modulus `≤ 1` does not increase a scaled seminorm**:
`|c f|_{-k;y} ≤ |f|_{-k;y}` when `|c| ≤ 1` (the forcing and undifferentiated entries of
lem:regular-cutoff's `|h Ψ|_y`, `|h g|_y`, L21896–21898). -/
theorem scaledSeminorm_weightMul_le (pos : α → τ → Prop) (ξ : τ → ℝ)
    (k : ℕ) (y : τ) {c : α → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) (f : α → tracelessSubmodule n) :
    scaledSeminorm n pos ξ k y (weightMul n c f) ≤ scaledSeminorm n pos ξ k y f := by
  refine scaledSeminorm_le (apply_nonneg _ _) fun i hi ↦ ?_
  refine le_trans ?_ (norm_le_scaledSeminorm hi f)
  rw [weightMul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hc i)) (by positivity)

/-- **The discrete Leibniz step of a scaled seminorm** (the product rule for a first difference,
lem:regular-cutoff, proof L21896–21897): if at every index `b` at `y` the new difference obeys
`|g' b| ≤ |g b| + ϑ⁻¹ ξ_y⁻¹ |f x|` for an index `x` of `f` at `y`, and the entries
`|g|_{-(k+1);y}`, `|f|_{-k;y}` are `≤ C`, then `|g'|_{-(k+1);y} ≤ (1 + ϑ⁻¹) C`. -/
theorem scaledSeminorm_le_of_leibniz {α' : Type*} [Fintype α']
    {pos : α → τ → Prop} {pos' : α' → τ → Prop} {ξ : τ → ℝ} {k : ℕ} {y : τ} {ϑ C : ℝ}
    (hϑ : 0 < ϑ) {g g' : α → tracelessSubmodule n} {f : α' → tracelessSubmodule n}
    (hg : scaledSeminorm n pos ξ (k + 1) y g ≤ C) (hf : scaledSeminorm n pos' ξ k y f ≤ C)
    (h : ∀ b, pos b y → ∃ x, pos' x y ∧ ‖g' b‖ ≤ ‖g b‖ + ϑ⁻¹ * |ξ y|⁻¹ * ‖f x‖) :
    scaledSeminorm n pos ξ (k + 1) y g' ≤ (1 + ϑ⁻¹) * C := by
  have hC : 0 ≤ C := (apply_nonneg _ _).trans hg
  refine scaledSeminorm_le (by positivity) fun b hb ↦ ?_
  obtain ⟨x, hx, hle⟩ := h b hb
  have h1 := (norm_le_scaledSeminorm hb g).trans hg
  have h2 := (norm_le_scaledSeminorm hx f).trans hf
  have hpow : |ξ y| ^ (k + 1) * |ξ y|⁻¹ ≤ |ξ y| ^ k := by
    rcases (abs_nonneg (ξ y)).eq_or_lt with h0 | h0
    · rw [← h0, zero_pow (Nat.succ_ne_zero k), zero_mul]
      positivity
    · rw [pow_succ, mul_assoc, mul_inv_cancel₀ h0.ne', mul_one]
  have hϑ' : 0 ≤ ϑ⁻¹ := (inv_pos.2 hϑ).le
  calc |ξ y| ^ (k + 1) * ‖g' b‖
      ≤ |ξ y| ^ (k + 1) * (‖g b‖ + ϑ⁻¹ * |ξ y|⁻¹ * ‖f x‖) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = |ξ y| ^ (k + 1) * ‖g b‖ + ϑ⁻¹ * ((|ξ y| ^ (k + 1) * |ξ y|⁻¹) * ‖f x‖) := by ring
    _ ≤ C + ϑ⁻¹ * (|ξ y| ^ k * ‖f x‖) := by
        gcongr
    _ ≤ C + ϑ⁻¹ * C := by gcongr
    _ = (1 + ϑ⁻¹) * C := by ring

/-- **A coefficient of size `B ξ_y^{-m}` lowers the weight by `m`**: if `ξ_y^m |c(i)| ≤ B` at the
indices at `y`, then `|c f|_{-(j+m);y} ≤ B |f|_{-j;y}` (the weight bookkeeping of
eq:regular-cutoff-laplacian-bounds, L21814–21820). -/
theorem scaledSeminorm_weightMul_le_of_norm_le (pos : α → τ → Prop) (ξ : τ → ℝ) (j m : ℕ)
    (y : τ) {c : α → ℂ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i, pos i y → |ξ y| ^ m * ‖c i‖ ≤ B)
    (f : α → tracelessSubmodule n) :
    scaledSeminorm n pos ξ (j + m) y (weightMul n c f) ≤ B * scaledSeminorm n pos ξ j y f := by
  refine scaledSeminorm_le (mul_nonneg hB (apply_nonneg _ _)) fun i hi ↦ ?_
  calc |ξ y| ^ (j + m) * ‖weightMul n c f i‖ = (|ξ y| ^ m * ‖c i‖) * (|ξ y| ^ j * ‖f i‖) := by
        rw [weightMul_apply, norm_smul, pow_add]
        ring
    _ ≤ B * (|ξ y| ^ j * ‖f i‖) := mul_le_mul_of_nonneg_right (hc i hi) (by positivity)
    _ ≤ B * scaledSeminorm n pos ξ j y f :=
        mul_le_mul_of_nonneg_left (norm_le_scaledSeminorm hi f) hB

end Position

/-! ### The seminorms of the fifth system -/

namespace BackgroundSystem

variable (σ β τ ρ γ : Type*) in
/-- **The positions and scales of the fifth system's indices** (YM3 L17984–17988): "A bare site's
position is the top of its cell; the position of an inner bond, or of a bond with an additional
direction index, is that of its initial point. A top is its own position, and a row has the
position `y(c)`": the relations `site x y`, `bond b y`, `row c y`, `diff i y` ("the position of
the index is the top `y`") and the scale `ξ_y` of a top. -/
structure Positions where
  /-- The position of a site (the top of its cell). -/
  site : σ → τ → Prop
  /-- The position of an inner bond (that of its initial point). -/
  bond : β → τ → Prop
  /-- The position `y(c)` of a row. -/
  row : ρ → τ → Prop
  /-- The position of a bond with an additional direction index (that of its initial point). -/
  diff : γ → τ → Prop
  /-- The scale `ξ_y` of a top. -/
  scale : τ → ℝ

variable {n σ β τ ρ γ : Type*} [Fintype n] [DecidableEq n] [Fintype σ] [Fintype β] [Fintype τ]
  [Fintype ρ] [Fintype γ]

/-- **The solution seminorm** `|Ψ|_{𝐔,y}` (I-64-3, YM3 L17990–17996, with the covariant
differences of L19337–19340): for `Ψ = (A; v, w, σ; p, q, r; ω)`,
`max{|A|_{-1;y}, |∇A|_{-2;y}, |v|_{0;y}, |Dv|_{-1;y}, |w|_{-2;y}, |Dw|_{-3;y}, |σ|_{-4;y},`
`|p|_{-2;y}, |q|_{0;y}, |Dq|_{-1;y}, |r|_{-4;y}, |ω|_{-3;y}}`, `D` the gradient of the system
`S` (at `𝐔`) and `∇` the difference of the bond fields. -/
noncomputable def solutionSeminorm (S : BackgroundSystem n σ β τ ρ) (P : Positions σ β τ ρ γ)
    (nabla : (β → tracelessSubmodule n) →ₗ[ℂ] γ → tracelessSubmodule n) (y : τ) :
    Seminorm ℂ (FifthSpace n σ β τ ρ) :=
  (scaledSeminorm n P.bond P.scale 1 y).comp (LinearMap.fst ℂ _ _) ⊔
  (scaledSeminorm n P.diff P.scale 2 y).comp (nabla ∘ₗ LinearMap.fst ℂ _ _) ⊔
  (scaledSeminorm n P.site P.scale 0 y).comp (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) ⊔
  (scaledSeminorm n P.bond P.scale 1 y).comp
    (S.gradient ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) ⊔
  (scaledSeminorm n P.site P.scale 2 y).comp
    (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) ⊔
  (scaledSeminorm n P.bond P.scale 3 y).comp
    (S.gradient ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) ⊔
  (scaledSeminorm n (· = ·) P.scale 4 y).comp
    (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) ⊔
  (scaledSeminorm n P.site P.scale 2 y).comp
    (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ
      LinearMap.snd ℂ _ _) ⊔
  (scaledSeminorm n P.site P.scale 0 y).comp
    (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) ⊔
  (scaledSeminorm n P.bond P.scale 1 y).comp
    (S.gradient ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) ⊔
  (scaledSeminorm n (· = ·) P.scale 4 y).comp
    (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) ⊔
  (scaledSeminorm n P.row P.scale 3 y).comp
    (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)

/-- **The twelve entries of the solution seminorm** (I-64-3): `|Ψ|_{𝐔,y} ≤ C` iff each entry
is. -/
theorem solutionSeminorm_le_iff (S : BackgroundSystem n σ β τ ρ) (P : Positions σ β τ ρ γ)
    (nabla : (β → tracelessSubmodule n) →ₗ[ℂ] γ → tracelessSubmodule n) (y : τ)
    (Ψ : FifthSpace n σ β τ ρ) {C : ℝ} :
    S.solutionSeminorm P nabla y Ψ ≤ C ↔
      scaledSeminorm n P.bond P.scale 1 y Ψ.1 ≤ C ∧
      scaledSeminorm n P.diff P.scale 2 y (nabla Ψ.1) ≤ C ∧
      scaledSeminorm n P.site P.scale 0 y Ψ.2.1 ≤ C ∧
      scaledSeminorm n P.bond P.scale 1 y (S.gradient Ψ.2.1) ≤ C ∧
      scaledSeminorm n P.site P.scale 2 y Ψ.2.2.1 ≤ C ∧
      scaledSeminorm n P.bond P.scale 3 y (S.gradient Ψ.2.2.1) ≤ C ∧
      scaledSeminorm n (· = ·) P.scale 4 y Ψ.2.2.2.1 ≤ C ∧
      scaledSeminorm n P.site P.scale 2 y Ψ.2.2.2.2.1 ≤ C ∧
      scaledSeminorm n P.site P.scale 0 y Ψ.2.2.2.2.2.1 ≤ C ∧
      scaledSeminorm n P.bond P.scale 1 y (S.gradient Ψ.2.2.2.2.2.1) ≤ C ∧
      scaledSeminorm n (· = ·) P.scale 4 y Ψ.2.2.2.2.2.2.1 ≤ C ∧
      scaledSeminorm n P.row P.scale 3 y Ψ.2.2.2.2.2.2.2 ≤ C := by
  simp only [solutionSeminorm, Seminorm.sup_apply, sup_le_iff, Seminorm.comp_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, and_assoc]

omit [Fintype γ] in
/-- **The forcing seminorm** `|g|_y` (I-64-4, YM3 L18007–18014; unchanged in the complex system,
L19341): for `g = (f₁, …, f₈; X₅) ∈ 𝓕^{[5]} = 𝒳 × 𝒜`, `max{|f₁|_{-3;y}, |f₂|_{-2;y},`
`|f₃|_{-4;y}, |f₄|_{0;y}, |f₅|_{-4;y}, |X₅|_{-3;y}, |f₆|_{-2;y}, |f₇|_{0;y}, |f₈|_{-1;y}}`
(`f₁`, `X₅` bond fields, `f₂, f₃, f₅, f₆` site fields, `f₄, f₇` top fields, `f₈` a row field). -/
noncomputable def forcingSeminorm (P : Positions σ β τ ρ γ) (y : τ) :
    Seminorm ℂ (FifthSpace n σ β τ ρ × (β → tracelessSubmodule n)) :=
  (scaledSeminorm n P.bond P.scale 3 y).comp (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.fst ℂ _ _) ⊔
  (scaledSeminorm n P.site P.scale 2 y).comp
    (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.fst ℂ _ _) ⊔
  (scaledSeminorm n P.site P.scale 4 y).comp
    (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.fst ℂ _ _) ⊔
  (scaledSeminorm n (· = ·) P.scale 0 y).comp
    (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ
      LinearMap.fst ℂ _ _) ⊔
  (scaledSeminorm n P.site P.scale 4 y).comp
    (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.fst ℂ _ _) ⊔
  (scaledSeminorm n P.bond P.scale 3 y).comp (LinearMap.snd ℂ _ _) ⊔
  (scaledSeminorm n P.site P.scale 2 y).comp
    (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.fst ℂ _ _) ⊔
  (scaledSeminorm n (· = ·) P.scale 0 y).comp
    (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.fst ℂ _ _) ⊔
  (scaledSeminorm n P.row P.scale 1 y).comp
    (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.fst ℂ _ _)

omit [Fintype γ] in
/-- **The nine entries of the forcing seminorm** (I-64-4): `|g|_y ≤ C` iff each entry is. -/
theorem forcingSeminorm_le_iff (P : Positions σ β τ ρ γ) (y : τ)
    (g : FifthSpace n σ β τ ρ × (β → tracelessSubmodule n)) {C : ℝ} :
    forcingSeminorm P y g ≤ C ↔
      scaledSeminorm n P.bond P.scale 3 y g.1.1 ≤ C ∧
      scaledSeminorm n P.site P.scale 2 y g.1.2.1 ≤ C ∧
      scaledSeminorm n P.site P.scale 4 y g.1.2.2.1 ≤ C ∧
      scaledSeminorm n (· = ·) P.scale 0 y g.1.2.2.2.1 ≤ C ∧
      scaledSeminorm n P.site P.scale 4 y g.1.2.2.2.2.1 ≤ C ∧
      scaledSeminorm n P.bond P.scale 3 y g.2 ≤ C ∧
      scaledSeminorm n P.site P.scale 2 y g.1.2.2.2.2.2.1 ≤ C ∧
      scaledSeminorm n (· = ·) P.scale 0 y g.1.2.2.2.2.2.2.1 ≤ C ∧
      scaledSeminorm n P.row P.scale 1 y g.1.2.2.2.2.2.2.2 ≤ C := by
  simp only [forcingSeminorm, Seminorm.sup_apply, sup_le_iff, Seminorm.comp_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, and_assoc]

/-- **The solution seminorm under multiplication by a cutoff** (lem:regular-cutoff, last clause
`|hΨ|_y ≤ 2|Ψ|_y`, proof L21896–21898, at the generic system): for multiplication `fifthMul` by
functions of modulus `≤ 1` on the four index kinds and the discrete product rules of `D` and `∇`
at `y` — `|D(c v)(b)| ≤ |Dv(b)| + ϑ⁻¹ ξ_y⁻¹ |v(x)|` and `|∇(c A)(i)| ≤ |∇A(i)| + ϑ⁻¹ ξ_y⁻¹ |A(b)|`
for an index `x`, resp. `b`, at `y` — `|c Ψ|_y ≤ (1 + ϑ⁻¹)|Ψ|_y`. -/
theorem solutionSeminorm_fifthMul_le (S : BackgroundSystem n σ β τ ρ) (P : Positions σ β τ ρ γ)
    (nabla : (β → tracelessSubmodule n) →ₗ[ℂ] γ → tracelessSubmodule n) (y : τ) {cσ : σ → ℂ}
    {cβ : β → ℂ} {cτ : τ → ℂ} {cρ : ρ → ℂ} {ϑ : ℝ} (hϑ : 0 < ϑ) (hσ : ∀ x, ‖cσ x‖ ≤ 1)
    (hβ : ∀ b, ‖cβ b‖ ≤ 1) (hτ : ∀ z, ‖cτ z‖ ≤ 1) (hρ : ∀ c, ‖cρ c‖ ≤ 1)
    (hD : ∀ (f : σ → tracelessSubmodule n) b, P.bond b y → ∃ x, P.site x y ∧
      ‖S.gradient (weightMul n cσ f) b‖ ≤ ‖S.gradient f b‖ + ϑ⁻¹ * |P.scale y|⁻¹ * ‖f x‖)
    (hN : ∀ (A : β → tracelessSubmodule n) i, P.diff i y → ∃ b, P.bond b y ∧
      ‖nabla (weightMul n cβ A) i‖ ≤ ‖nabla A i‖ + ϑ⁻¹ * |P.scale y|⁻¹ * ‖A b‖)
    (Ψ : FifthSpace n σ β τ ρ) :
    S.solutionSeminorm P nabla y (fifthMul n cσ cβ cτ cρ Ψ) ≤
      (1 + ϑ⁻¹) * S.solutionSeminorm P nabla y Ψ := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
    (solutionSeminorm_le_iff S P nabla y Ψ).1 le_rfl
  have hC : 0 ≤ S.solutionSeminorm P nabla y Ψ := apply_nonneg _ _
  have h1 : S.solutionSeminorm P nabla y Ψ ≤ (1 + ϑ⁻¹) * S.solutionSeminorm P nabla y Ψ :=
    le_mul_of_one_le_left hC (le_add_of_nonneg_right (inv_pos.2 hϑ).le)
  refine (solutionSeminorm_le_iff S P nabla y _).2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((scaledSeminorm_weightMul_le _ _ _ _ hβ _).trans e1).trans h1
  · exact scaledSeminorm_le_of_leibniz (k := 1) hϑ e2 e1 fun i hi ↦ hN Ψ.1 i hi
  · exact ((scaledSeminorm_weightMul_le _ _ _ _ hσ _).trans e3).trans h1
  · exact scaledSeminorm_le_of_leibniz (k := 0) hϑ e4 e3 fun b hb ↦ hD Ψ.2.1 b hb
  · exact ((scaledSeminorm_weightMul_le _ _ _ _ hσ _).trans e5).trans h1
  · exact scaledSeminorm_le_of_leibniz (k := 2) hϑ e6 e5 fun b hb ↦ hD Ψ.2.2.1 b hb
  · exact ((scaledSeminorm_weightMul_le _ _ _ _ hτ _).trans e7).trans h1
  · exact ((scaledSeminorm_weightMul_le _ _ _ _ hσ _).trans e8).trans h1
  · exact ((scaledSeminorm_weightMul_le _ _ _ _ hσ _).trans e9).trans h1
  · exact scaledSeminorm_le_of_leibniz (k := 0) hϑ e10 e9 fun b hb ↦ hD Ψ.2.2.2.2.2.1 b hb
  · exact ((scaledSeminorm_weightMul_le _ _ _ _ hτ _).trans e11).trans h1
  · exact ((scaledSeminorm_weightMul_le _ _ _ _ hρ _).trans e12).trans h1

omit [Fintype γ] in
/-- **The forcing seminorm under multiplication by a cutoff** (lem:regular-cutoff, last clause
`|hg|_y ≤ |g|_y`, L21898: "the forcing norm contains no derivatives"): multiplication of
`g = (f₁, …, f₈; X₅)` by functions of modulus `≤ 1`, `X₅` with the bond function. -/
theorem forcingSeminorm_fifthMul_le (P : Positions σ β τ ρ γ) (y : τ) {cσ : σ → ℂ}
    {cβ : β → ℂ} {cτ : τ → ℂ} {cρ : ρ → ℂ} (hσ : ∀ x, ‖cσ x‖ ≤ 1)
    (hβ : ∀ b, ‖cβ b‖ ≤ 1) (hτ : ∀ z, ‖cτ z‖ ≤ 1) (hρ : ∀ c, ‖cρ c‖ ≤ 1)
    (g : FifthSpace n σ β τ ρ × (β → tracelessSubmodule n)) :
    forcingSeminorm P y (fifthMul n cσ cβ cτ cρ g.1, weightMul n cβ g.2) ≤
      forcingSeminorm P y g := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := (forcingSeminorm_le_iff P y g).1 le_rfl
  exact (forcingSeminorm_le_iff P y _).2
    ⟨(scaledSeminorm_weightMul_le _ _ _ _ hβ _).trans e1,
      (scaledSeminorm_weightMul_le _ _ _ _ hσ _).trans e2,
      (scaledSeminorm_weightMul_le _ _ _ _ hσ _).trans e3,
      (scaledSeminorm_weightMul_le _ _ _ _ hτ _).trans e4,
      (scaledSeminorm_weightMul_le _ _ _ _ hσ _).trans e5,
      (scaledSeminorm_weightMul_le _ _ _ _ hβ _).trans e6,
      (scaledSeminorm_weightMul_le _ _ _ _ hσ _).trans e7,
      (scaledSeminorm_weightMul_le _ _ _ _ hτ _).trans e8,
      (scaledSeminorm_weightMul_le _ _ _ _ hρ _).trans e9⟩

end BackgroundSystem

/-! ### The seminorms of a region sequence -/

section Region

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]
  {n : Type*} [Fintype n] [DecidableEq n]

variable (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))

/-- **The positions of a region sequence** (YM3 L17984–17988): a site of `Ω₀` at the top of its
cell (`sitePosition`), an inner bond and a bond with a direction index at the top of their initial
point (`bondPosition`), a row at the top `y_c` (`IsRowOver`, L3958–3966), and the scale
`ξ_y = L^{-i}` of a top of carrier level `i` (YM3's `ξ_{K-i}`). -/
noncomputable def regionPositions :
    BackgroundSystem.Positions ↥(Ω 0) ↥(innerBonds (Pi.single · 1) (Ω 0)) (TopIndex ι L N K Ω)
      (RowIndex (reducedRows L N K Ω)) (↥(innerBonds (Pi.single · 1) (Ω 0)) × ι) where
  site x y := sitePosition Ω x = y
  bond b y := bondPosition Ω b = y
  row c y := IsRowOver Ω {y} c
  diff bν y := bondPosition Ω bν.1 = y
  scale y := levelSpacing L y.1

variable (n) in
/-- **The covariant difference of the bond fields of a region** `∇A` (YM3 L17944–17946,
L19254–19262): `(∇A)(b, ν) = ∇_ν A(b) = ξ⁻¹ (Ad 𝐔(⟨b₋, ν⟩) A(b + ξ e_ν) - A(b))` at every inner
bond `b` of `Ω₀` and direction `ν`, `A` extended by zero (`covariantDifference`), `ξ = L^{-K}`. -/
noncomputable def regionBondDifference
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) :
    (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) →ₗ[ℂ]
      ↥(innerBonds (Pi.single · 1) (Ω 0)) × ι → tracelessSubmodule n :=
  LinearMap.pi fun bν ↦ covariantDifference n (Pi.single · 1) (levelSpacing L K) U bν.2 bν.1.1 ∘ₗ
    innerExtend n (Pi.single · 1) (Ω 0)

/-- **The solution seminorm of a region sequence** `|Ψ|_{𝐔,y}` (I-64-3 with L19337–19340) in the
background system of `Ω` with ambient region `amb` at the pair `P = (𝐔, 𝐉)`: the region's
positions, its covariant gradient `D` and the covariant difference `∇` at `𝐔`. -/
noncomputable def regionSolutionSeminorm (amb : Finset (ι → ZMod (towerSize L N K)))
    (P : Pair ι n (BareSite ι L N K)) (y : TopIndex ι L N K Ω) :
    Seminorm ℂ (RegionFifthSpace n L N K Ω) :=
  (backgroundSystemIn L N K Ω amb P).solutionSeminorm (regionPositions Ω)
    (regionBondDifference n Ω P.1) y

variable (n) in
/-- **The forcing seminorm of a region sequence** `|g|_y` (I-64-4) with the region's positions. -/
noncomputable def regionForcingSeminorm (y : TopIndex ι L N K Ω) :
    Seminorm ℂ (RegionFifthSpace n L N K Ω × (↥(innerBonds (Pi.single · 1) (Ω 0)) →
      tracelessSubmodule n)) :=
  BackgroundSystem.forcingSeminorm (regionPositions Ω) y

/-- **Witness of the region positions**: every site of `Ω₀` has the position of its top, and the
scale of a top of level `i` is `L^{-i} > 0`. -/
theorem regionPositions_site_sitePosition (x : ↥(Ω 0)) :
    (regionPositions Ω).site x (sitePosition Ω x) ∧
      0 < (regionPositions Ω).scale (sitePosition Ω x) :=
  ⟨rfl, levelSpacing_pos (NeZero.pos L) _⟩

/-- **The site entry of the region's solution seminorm**: `|v(x)| ≤ |Ψ|_{𝐔,y}` at the top `y` of
the site `x` (the entry `|v|_{0;y}` of I-64-3). -/
theorem norm_le_regionSolutionSeminorm_site (amb : Finset (ι → ZMod (towerSize L N K)))
    (P : Pair ι n (BareSite ι L N K)) (Ψ : RegionFifthSpace n L N K Ω) (x : ↥(Ω 0)) :
    ‖Ψ.2.1 x‖ ≤ regionSolutionSeminorm Ω amb P (sitePosition Ω x) Ψ := by
  have h := (BackgroundSystem.solutionSeminorm_le_iff _ _ _ _ Ψ).1
    (le_refl (regionSolutionSeminorm Ω amb P (sitePosition Ω x) Ψ))
  refine le_trans ?_ h.2.2.1
  rw [scaledSeminorm_apply, pow_zero, one_mul]
  exact norm_le_positionSeminorm (pos := (regionPositions Ω).site) rfl _

end Region

end LatticeGauge.LargeField
