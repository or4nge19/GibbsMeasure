/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.Pi.NullGraph
public import GibbsMeasure.Model.LatticeGauge.LargeField.Step

/-!
# Integrated stability of a finite history expansion

The upper stability bound of T. Bałaban, CMP 119 (1988) 243, Corollary 3, (2.50), restated as
CMP 122 (1989) 355, (0.1), is printed pointwise, `ρ_k(V) ≤ exp (E₊ N_k)`. **It is false as
printed** (RS4 §2.1, RS15 §4.1): a live second-class term carries
a gauge-fixing delta, a positive measure on a graph of one coordinate, which is null for product
Haar measure (`MeasureTheory.Measure.pi_eq_zero_of_subset_graph`); a measure with such a summand
is not absolutely continuous with respect to product Haar measure
(`not_absolutelyContinuous_of_live`) and is dominated by no multiple of it
(`not_le_smul_of_live`). Every use of (2.50) needs only the total mass; this file proves that
replacement.

**Theorem** (`sum_apply_univ_le_exp`, RS4 Theorem 2): if the history measures `τ_S` of a finite
expansion `μ_k = ∑_S τ_S` obey `τ_S(univ) ≤ M_k(S) exp (q_k(S) + (C_Γ + C_maj) N_k)` and
`∑_S M_k(S) exp q_k(S) ≤ exp (c_M N_k)`, then `μ_k(univ) ≤ exp ((C_Γ + C_maj + c_M) N_k)`; every
bounded integrand then has `|∫ F dμ_k| ≤ ‖F‖_∞ exp ((C_Γ + C_maj + c_M) N_k)`
(`norm_integral_sum_le_exp`). The finite form is `sum_apply_univ_le_mul`. Passing to a coarser
level with fewer cells (`exp_mul_le_exp_mul_of_le`, RS4 (2.18)) uses `E₊ ≥ 0`. The lower member
of (2.50) is a measure inequality (`withDensity_le_of_neverLarge`, RS5 (4.2)).

**The assembly** (RS15 §3, [CA] Thm 4.33 from its inputs, Bałaban-free):
* `sum_apply_univ_le_exp_of_vacuum`: (i-b), upper member. The label-wise vacuum bound (h4c)
  `-E(S) ≤ C_Γ |Γ_k(S)| + z(S)`, the fibre majorant (h5)
  `τ_S(univ) ≤ M(S) exp (-E(S) + C_maj ∑_{n ≤ k} |Γ_n(S)|)` and the history sum (h6)
  `∑_S M(S) exp q(S) ≤ exp (c_M N)` give `μ_k(univ) ≤ exp ((C_Γ + C_maj + c_M) N)` (RS15
  (3.14)–(3.17)); with a disintegration over a probability law of the exterior variables, (h5)
  is the fibre bound (`bind_apply_univ_le_of_isProbabilityMeasure`, RS15 (3.14)).
* `sum_apply_univ_le_exp_of_vacuum_log`: the same with
  `C_Γ(g_k) = (3/2)(N_g² - 1)(ℓ_k + B♯ γ²) + C_𝔯` (RS15 (3.5)), i.e.
  `E₊(g_k) = (3/2)(N_g² - 1)(log g_k⁻² + B♯ γ²) + C_𝔯 + C_maj + c_M` (RS15 (3.18)).
* `withDensity_le_of_neverLarge_of_vacuum`: (i-b), lower member, from (h2) and the never-large
  vacuum decomposition (h4a) `-E∅ = 𝔩 - 𝔯`, `𝔩 ≥ 0`, `|𝔯| ≤ C_𝔯 N`: `E₋ = C_E + C_𝔯` (RS15
  (3.9)–(3.13)).
* `apply_univ_le_exp_of_apply_univ_eq`: (i-c) with the comparison of levels (RS15 (3.22)):
  equal masses (`apply_univ_eq_of_step`) and fewer cells at the top give
  `∫ρ_j ≤ exp (E₊ N_j)` for every `j ≤ K`.

**Owed for the actual histories** (register rows): the hypotheses are [CA] Thm 4.33 (h1) (finite
positive decomposition), (h2), (h3) (perturbative range), (h4)(a), (h4)(c) (vacuum energy), (h5)
(fibre majorant), (h6) (history summability), (h7) (unit block fibres) for the physical
histories. None is assumed here.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LatticeGauge.LargeField

variable {Ω H : Type*} [MeasurableSpace Ω]

/-- **A finite history sum of measures** whose masses are bounded by weights times a common
factor has mass at most the total weight times that factor. -/
theorem sum_apply_univ_le_mul (s : Finset H) (τ : H → Measure Ω) (W : H → ℝ≥0∞) {C D : ℝ≥0∞}
    (hτ : ∀ h ∈ s, τ h univ ≤ W h * C) (hW : ∑ h ∈ s, W h ≤ D) :
    (∑ h ∈ s, τ h) univ ≤ D * C := by
  rw [Measure.finsetSum_apply]
  calc ∑ h ∈ s, τ h univ ≤ ∑ h ∈ s, W h * C := Finset.sum_le_sum hτ
    _ = (∑ h ∈ s, W h) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ D * C := by gcongr

/-- **Integrated stability of a finite history expansion** (RS4 Theorem 2, (2.4)–(2.6); the
replacement of the pointwise CMP 119 (2.50) = CMP 122b (0.1)): from the history bounds
`τ_S(univ) ≤ M(S) exp (q(S) + (C_Γ + C_maj) N)` and the summability
`∑_S M(S) exp q(S) ≤ exp (c_M N)`, the total mass is at most `exp ((C_Γ + C_maj + c_M) N)`. -/
theorem sum_apply_univ_le_exp (s : Finset H) (τ : H → Measure Ω) (M q : H → ℝ)
    {N CΓ Cmaj cM : ℝ} (hM : ∀ h ∈ s, 0 ≤ M h)
    (hmass : ∀ h ∈ s, τ h univ ≤ ENNReal.ofReal (M h * Real.exp (q h + (CΓ + Cmaj) * N)))
    (hsum : ∑ h ∈ s, M h * Real.exp (q h) ≤ Real.exp (cM * N)) :
    (∑ h ∈ s, τ h) univ ≤ ENNReal.ofReal (Real.exp ((CΓ + Cmaj + cM) * N)) := by
  have hnn : ∀ h ∈ s, 0 ≤ M h * Real.exp (q h + (CΓ + Cmaj) * N) :=
    fun h hh ↦ mul_nonneg (hM h hh) (Real.exp_pos _).le
  rw [Measure.finsetSum_apply]
  calc ∑ h ∈ s, τ h univ
      ≤ ∑ h ∈ s, ENNReal.ofReal (M h * Real.exp (q h + (CΓ + Cmaj) * N)) :=
        Finset.sum_le_sum hmass
    _ = ENNReal.ofReal (∑ h ∈ s, M h * Real.exp (q h + (CΓ + Cmaj) * N)) :=
        (ENNReal.ofReal_sum_of_nonneg hnn).symm
    _ ≤ ENNReal.ofReal (Real.exp ((CΓ + Cmaj + cM) * N)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsplit : ∑ h ∈ s, M h * Real.exp (q h + (CΓ + Cmaj) * N) =
            Real.exp ((CΓ + Cmaj) * N) * ∑ h ∈ s, M h * Real.exp (q h) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [Real.exp_add]
          ring
        rw [hsplit, show (CΓ + Cmaj + cM) * N = (CΓ + Cmaj) * N + cM * N by ring,
          Real.exp_add]
        exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

/-- **Bounded insertions** (RS4 (2.7)): under the hypotheses of `sum_apply_univ_le_exp`, every
integrand bounded by `C` has `‖∫ F dμ_k‖ ≤ C exp ((C_Γ + C_maj + c_M) N)`. -/
theorem norm_integral_sum_le_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset H) (τ : H → Measure Ω) (M q : H → ℝ) {N CΓ Cmaj cM C : ℝ}
    (hM : ∀ h ∈ s, 0 ≤ M h)
    (hmass : ∀ h ∈ s, τ h univ ≤ ENNReal.ofReal (M h * Real.exp (q h + (CΓ + Cmaj) * N)))
    (hsum : ∑ h ∈ s, M h * Real.exp (q h) ≤ Real.exp (cM * N)) {F : Ω → E} (hC : 0 ≤ C)
    (hF : ∀ x, ‖F x‖ ≤ C) :
    ‖∫ x, F x ∂(∑ h ∈ s, τ h)‖ ≤ C * Real.exp ((CΓ + Cmaj + cM) * N) := by
  have hle := sum_apply_univ_le_exp s τ M q hM hmass hsum
  have hfin : IsFiniteMeasure (∑ h ∈ s, τ h) :=
    ⟨hle.trans_lt ENNReal.ofReal_lt_top⟩
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hF)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hle

/-- **Passing to fewer cells** (RS4 (2.18)): for `E ≥ 0` and `N' ≤ N`,
`exp (E N') ≤ exp (E N)`. -/
theorem exp_mul_le_exp_mul_of_le {E N N' : ℝ} (hE : 0 ≤ E) (hN : N' ≤ N) :
    Real.exp (E * N') ≤ Real.exp (E * N) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hN hE)

/-! ### Singularity of a live delta -/

/-- **A live summand carried by a null set breaks absolute continuity** (RS4 (2.2)): if `τ ≤ μ`,
`τ N > 0` and `ν N = 0`, then `μ` is not absolutely continuous with respect to `ν`. -/
theorem not_absolutelyContinuous_of_live {μ τ ν : Measure Ω} {N : Set Ω} (hνN : ν N = 0)
    (hτN : 0 < τ N) (hτμ : τ ≤ μ) : ¬ μ ≪ ν := fun hac ↦
  (hτN.trans_le (Measure.le_iff'.1 hτμ N)).ne' (hac hνN)

/-- **No Haar domination** (RS4 (2.2)): under the hypotheses of
`not_absolutelyContinuous_of_live`, `μ ≤ C • ν` holds for no `C : ℝ≥0∞`; this refutes the
pointwise reading of CMP 119 (2.50) = CMP 122b (0.1) whenever a live delta is present. -/
theorem not_le_smul_of_live {μ τ ν : Measure Ω} {N : Set Ω} (hνN : ν N = 0) (hτN : 0 < τ N)
    (hτμ : τ ≤ μ) (C : ℝ≥0∞) : ¬ μ ≤ C • ν := fun hle ↦ by
  have h := (Measure.le_iff'.1 hτμ N).trans (Measure.le_iff'.1 hle N)
  rw [Measure.smul_apply, hνN, smul_zero] at h
  exact hτN.ne' (le_antisymm (h.trans_eq rfl) zero_le)

/-! ### The lower member -/

/-- **A smaller exponent gives a smaller measure**: if `m.withDensity (χ e^φ) ≤ μ` and `ψ ≤ φ`,
then `m.withDensity (χ e^ψ) ≤ μ`. -/
theorem withDensity_le_of_exponent_le {m μ : Measure Ω} {χ : Ω → ℝ≥0∞} {φ ψ : Ω → ℝ}
    (hle : m.withDensity (fun x ↦ χ x * ENNReal.ofReal (Real.exp (φ x))) ≤ μ)
    (hψ : ∀ x, ψ x ≤ φ x) :
    m.withDensity (fun x ↦ χ x * ENNReal.ofReal (Real.exp (ψ x))) ≤ μ :=
  (withDensity_mono (Filter.Eventually.of_forall fun x ↦ by
    have := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hψ x))
    gcongr)).trans hle

/-- **The lower member of the stability bound** (CMP 119 (2.50), lower member, correctly typed;
RS5 (4.2)): if the never-large history `χ e^{-g⁻²A + 𝐄 + 𝐑 - E∅} dm` is part of `μ`, with
`|𝐄| + |𝐑| ≤ C_E N` and `-E∅ ≥ -C_𝔯 N`, then `χ e^{-g⁻²A - (C_E + C_𝔯) N} dm ≤ μ`. -/
theorem withDensity_le_of_neverLarge {m μ : Measure Ω} {χ : Ω → ℝ≥0∞} {A E R : Ω → ℝ}
    {g2inv Eempty CE Cr N : ℝ}
    (hle : m.withDensity (fun x ↦ χ x * ENNReal.ofReal
      (Real.exp (-(g2inv * A x) + E x + R x - Eempty))) ≤ μ)
    (hER : ∀ x, |E x| + |R x| ≤ CE * N) (hE0 : -Eempty ≥ -(Cr * N)) :
    m.withDensity (fun x ↦ χ x * ENNReal.ofReal
      (Real.exp (-(g2inv * A x) - (CE + Cr) * N))) ≤ μ := by
  refine withDensity_le_of_exponent_le hle fun x ↦ ?_
  have h1 := neg_abs_le (E x)
  have h2 := neg_abs_le (R x)
  have h3 := hER x
  nlinarith

/-! ### The assembly from the inputs of [CA] Thm 4.33 (RS15 §3) -/

/-- **A disintegrated history term with a uniform fibre bound** (RS15 (3.14)): binding a
probability law of the exterior variables with fibre measures of mass at most `m` gives mass at
most `m`. -/
theorem bind_apply_univ_le_of_isProbabilityMeasure {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω'} [IsProbabilityMeasure P] {κ : Ω' → Measure Ω} (hκ : AEMeasurable κ P)
    {m : ℝ≥0∞} (hm : ∀ V, κ V univ ≤ m) : P.bind κ univ ≤ m := by
  simpa using bind_apply_univ_le hκ hm

/-- **Integrated upper stability from the label-wise inputs** (RS15 §3.2, (3.14)–(3.17); [CA]
Thm 4.33 (i-b) from (h4c), (h5), (h6)). For a finite history sum `∑_S τ_S` on a torus of `N`
cells, write `a(S) = |Γ_k(S)| ≤ N` for the top shell, `b(S) = ∑_{n<k} |Γ_n(S)|` for the lower
shells and `z(S) = ∑_j (C_log ℓ_{j-1} + C_loc) |Z_j^+(S)|_j`. If the vacuum term obeys (h4c)
`-E(S) ≤ C_Γ a(S) + z(S)`, the histories obey (h5) `τ_S(univ) ≤ M(S) e^{-E(S) + C_maj (b + a)(S)}`
and (h6) `∑_S M(S) e^{q(S)} ≤ e^{c_M N}`, `q = C_maj b + z`, and `C_Γ + C_maj ≥ 0`, then
`(∑_S τ_S)(univ) ≤ exp ((C_Γ + C_maj + c_M) N)`. -/
theorem sum_apply_univ_le_exp_of_vacuum (s : Finset H) (τ : H → Measure Ω) (M E a b z : H → ℝ)
    {N CΓ Cmaj cM : ℝ} (hM : ∀ h ∈ s, 0 ≤ M h) (hC : 0 ≤ CΓ + Cmaj) (ha : ∀ h ∈ s, a h ≤ N)
    (hvac : ∀ h ∈ s, -E h ≤ CΓ * a h + z h)
    (hmaj : ∀ h ∈ s, τ h univ ≤ ENNReal.ofReal (M h * Real.exp (-E h + Cmaj * (b h + a h))))
    (hsum : ∑ h ∈ s, M h * Real.exp (Cmaj * b h + z h) ≤ Real.exp (cM * N)) :
    (∑ h ∈ s, τ h) univ ≤ ENNReal.ofReal (Real.exp ((CΓ + Cmaj + cM) * N)) := by
  refine sum_apply_univ_le_exp s τ M (fun h ↦ Cmaj * b h + z h) hM (fun h hh ↦ ?_) hsum
  refine (hmaj h hh).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 ?_) (hM h hh)))
  have h1 := hvac h hh
  have h2 : (CΓ + Cmaj) * a h ≤ (CΓ + Cmaj) * N := mul_le_mul_of_nonneg_left (ha h hh) hC
  linarith

/-- **The explicit upper constant** (RS15 (3.5), (3.18)): `sum_apply_univ_le_exp_of_vacuum` with
`C_Γ(g_k) = (3/2)(N_g² - 1)(ℓ_k + B♯ γ²) + C_𝔯`, `ℓ_k = log g_k⁻² > 0`, `N_g ≥ 1`, `B♯ ≥ 0`,
`C_𝔯, C_maj ≥ 0`: the total mass is at most `exp (E₊ N)` with
`E₊ = (3/2)(N_g² - 1)(ℓ_k + B♯ γ²) + C_𝔯 + C_maj + c_M`. -/
theorem sum_apply_univ_le_exp_of_vacuum_log (s : Finset H) (τ : H → Measure Ω)
    (M E a b z : H → ℝ) {N Ng ℓ B γ Cr Cmaj cM : ℝ} (hNg : 1 ≤ Ng) (hℓ : 0 < ℓ) (hB : 0 ≤ B)
    (hCr : 0 ≤ Cr) (hCmaj : 0 ≤ Cmaj) (hM : ∀ h ∈ s, 0 ≤ M h) (ha : ∀ h ∈ s, a h ≤ N)
    (hvac : ∀ h ∈ s, -E h ≤ (3 / 2 * (Ng ^ 2 - 1) * (ℓ + B * γ ^ 2) + Cr) * a h + z h)
    (hmaj : ∀ h ∈ s, τ h univ ≤ ENNReal.ofReal (M h * Real.exp (-E h + Cmaj * (b h + a h))))
    (hsum : ∑ h ∈ s, M h * Real.exp (Cmaj * b h + z h) ≤ Real.exp (cM * N)) :
    (∑ h ∈ s, τ h) univ ≤
      ENNReal.ofReal
        (Real.exp ((3 / 2 * (Ng ^ 2 - 1) * (ℓ + B * γ ^ 2) + Cr + Cmaj + cM) * N)) := by
  have hC : 0 ≤ 3 / 2 * (Ng ^ 2 - 1) * (ℓ + B * γ ^ 2) + Cr + Cmaj := by
    have : 0 ≤ Ng ^ 2 - 1 := by nlinarith
    positivity
  exact sum_apply_univ_le_exp_of_vacuum s τ M E a b z hM hC ha hvac hmaj hsum

/-- **The lower member from the never-large vacuum decomposition** (RS15 (3.9)–(3.13); [CA] Thm
4.33 (i-b) from (h2), (h4a)): if the never-large history `χ e^{-g⁻²A + 𝐄 + 𝐑 - E∅} dm` is part of
`μ`, `|𝐄| + |𝐑| ≤ C_E N` and `-E∅ = 𝔩 - 𝔯` with `𝔩 ≥ 0`, `|𝔯| ≤ C_𝔯 N`, then
`χ e^{-g⁻²A - E₋ N} dm ≤ μ` with `E₋ = C_E + C_𝔯`. -/
theorem withDensity_le_of_neverLarge_of_vacuum {m μ : Measure Ω} {χ : Ω → ℝ≥0∞}
    {A E R : Ω → ℝ} {g2inv Eempty CE Cr N l r : ℝ}
    (hle : m.withDensity (fun x ↦ χ x * ENNReal.ofReal
      (Real.exp (-(g2inv * A x) + E x + R x - Eempty))) ≤ μ)
    (hER : ∀ x, |E x| + |R x| ≤ CE * N) (hdec : -Eempty = l - r) (hl : 0 ≤ l)
    (hr : |r| ≤ Cr * N) :
    m.withDensity (fun x ↦ χ x * ENNReal.ofReal
      (Real.exp (-(g2inv * A x) - (CE + Cr) * N))) ≤ μ :=
  withDensity_le_of_neverLarge hle hER (by linarith [le_abs_self r])

/-- **(i-c) with the comparison of levels** (RS15 (3.22)): if every level has the mass of the
level `0` (`apply_univ_eq_of_step`), the top level `K` has mass at most `exp (E₊ N_K)`, `E₊ ≥ 0`
and `N_K ≤ N_j`, then the level `j` has mass at most `exp (E₊ N_j)`. -/
theorem apply_univ_le_exp_of_apply_univ_eq {Y : ℕ → Type*} [∀ k, MeasurableSpace (Y k)]
    {ρ : ∀ k, Measure (Y k)} (hρ : ∀ k, ρ k univ = ρ 0 univ) {K j : ℕ} {E : ℝ} {Nc : ℕ → ℝ}
    (hK : ρ K univ ≤ ENNReal.ofReal (Real.exp (E * Nc K))) (hE : 0 ≤ E) (hN : Nc K ≤ Nc j) :
    ρ j univ ≤ ENNReal.ofReal (Real.exp (E * Nc j)) := by
  rw [hρ j, ← hρ K]
  exact hK.trans (ENNReal.ofReal_le_ofReal (exp_mul_le_exp_mul_of_le hE hN))

end LatticeGauge.LargeField
