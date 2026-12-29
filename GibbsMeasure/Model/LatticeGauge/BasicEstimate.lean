/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.UnitaryTaylor
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.DetConj
public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurl

/-!
# The basic estimate (1.54) for Bałaban's `D⋆ ∂U`, at the printed constants

T. Bałaban, *Spaces of regular gauge field configurations on a lattice and gauge fixing
conditions*, CMP 99 (1985), 75 (CMP 99a; local `reference_docs/10.1007@BF01466594`, §C, the
display (1.54), journal p. 85): for `U₁ = e^{i η A}` and a background `U₀`,

`D⋆_{U₁U₀} ∂(U₁U₀) = D⋆_{U₀} ∂U₀ + i η² D⋆_{U₀} D_{U₀} A + O₁(36 d α₂ (L^j η)⁻¹ |∇A| η²)`
`  + O₁(50 d α₂³ (L^j η)⁻³ η²) + O₁(10 d α₀ α₂ (L^j η)⁻³ η²)` on `Ω_j`,

under `|U₀(∂p) - 1| < α₀ η² (L^j η)⁻²` ((0.1)) and `|A| < α₂ (L^j η)⁻¹` ((1.41)). This is the
input (L7) of CMP 102b §F: (168) (`reference_docs/balaban1985-3`, F.md:167) is its flat case.

**Corrected local form (Divergences CMP99a-1.54).** Read on the bonds meeting `Ω_j` with the
bounds on those bonds only, (1.54) is false at the boundary of `Ω_j` (research note rs28 `l7.md`:
the opposite link of a boundary plaquette is not controlled). The theorem below takes the bounds on
a set `Ξ` of sites containing the complete stencil of the link (`x`, `x + e μ`, `x ± e ν`,
`x + e μ - e ν`), and proves the printed constants `36 d`, `50 d`, `10 d`, with no smallness
condition and no factor of the volume, the depth or the rank.

* `expProdDeriv₂_square_eq`, `norm_expProdDeriv₂_square_sub_le`: the second-order term of a
  plaquette, (1.49)–(1.50) (rs28 (L7.5)): `2 [a, d]` plus terms with a covariant difference,
  `≤ 24 r γ`.
* `norm_pairTerm_sub_le`: the two plaquettes of a link along `±ν`, in a C⋆-algebra.
* `squareHolonomy_twistField`: `(e^{i Y} W)(∂p) = P W(∂p) Q`, `P = e^{i y₁} e^{i Ad y₂}`,
  `Q = e^{-i Ad y₃} e^{-i y₄}` (the background curvature separated, rs28).
* `exists_squareHolonomy_twistField_expansion`: one plaquette to third order;
  `norm_pairTerm_twistField_sub_le`: the two plaquettes of a link along `±ν` on the lattice.
* `norm_plaquetteDivergence_twistField_sub_sub_le`: **the basic estimate (1.54) at the printed
  constants, corrected local form**: `‖D⋆∂U - D⋆∂W - i η² D⋆_W D_W A‖ ≤
  η⁻¹ d (36 r γ + 50 r³ + 10 r ε)` for `U = e^{i Y} W`, `Y = η A`, `‖Y‖ ≤ r`, `η ‖∇Y‖ ≤ γ` and the
  background plaquettes within `ε` of `1` on `Ξ` (`r = α₂ η (L^j η)⁻¹`, `γ = η² |∇A|`,
  `ε = α₀ η² (L^j η)⁻²` give (1.54)).
* `norm_plaquetteDivergence_twistField_one_le`: **CMP 102b (168)**: at the flat background, with
  `|A| ≤ ε' ℓ⁻¹`, `|∇A| ≤ ε' ℓ⁻²`, `|∂⋆∂A| ≤ ε' ℓ⁻³` on the stencil (`ℓ = L^j η`),
  `|D⋆_{U₁} ∂U₁| ≤ η² ℓ⁻³ (ε' + 86 d ε'²)`. The plaquette half of (168) ("similarly for
  `|∂U₁ - 1|`") is `Unitary.norm_coe_expUnitary_smul_mul_mul_inv_mul_inv_sub_one_le` at a flat
  plaquette: `|U₁(∂p) - 1| ≤ η² (2 |∇A| + 8 |A|²)`, i.e. `η² ℓ⁻² (2 ε' + 8 ε'²)` (rs28: the linear
  coefficient is `2`, the curl being two covariant differences).

The proof is rs28 L7 (Codex research note `codex/research/rs28/l7.md`), with the sharp unitary
Taylor bounds of `UnitaryTaylor`: the background curvature costs `8 d r ε` in the plaquettes and
`2 d r ε` in the backward transports; the quadratic term cancels between the two plaquettes of the
link up to `28 (d - 1) r γ`; the transported linear term costs `4 r γ + 24 r³` per direction; the
cubic remainders `(4 r)³ / 6` each.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### Algebra -/

section Algebra

/-- `‖x y - y x‖ ≤ 2 p q` for `‖x‖ ≤ p`, `‖y‖ ≤ q`. -/
theorem norm_commutator_le_of_le {x y : A} {p q : ℝ} (hx : ‖x‖ ≤ p) (hy : ‖y‖ ≤ q) :
    ‖x * y - y * x‖ ≤ 2 * p * q := by
  have h := mul_le_mul hx hy (norm_nonneg y) ((norm_nonneg x).trans hx)
  linarith [norm_mul_sub_mul_le x y]

/-- Unitary conjugation fixes `1`. -/
theorem unitaryConj_one (u : unitary A) : unitaryConj u 1 = 1 := by
  rw [unitaryConj_apply, mul_one, Unitary.mul_star_self_of_mem u.2]

/-- Unitary conjugation is multiplicative. -/
theorem unitaryConj_mul (u : unitary A) (x y : A) :
    unitaryConj u (x * y) = unitaryConj u x * unitaryConj u y := by
  simp only [unitaryConj_apply, mul_assoc]
  rw [← mul_assoc (star (u : A)) (u : A), Unitary.star_mul_self_of_mem u.2, one_mul]

/-- **The second-order term of a plaquette** (T. Bałaban, CMP 99 (1985), 75, (1.49)–(1.50); rs28
(L7.5)): for the generators `a, b, -c, -d` of a plaquette, with the covariant differences
`h = b - d`, `k = c - a`, `f''(0) = ∑ Hᵢ² + 2 ∑_{i<j} Hᵢ Hⱼ` (`List.expProdDeriv₂`) is
`2 [a, d] + (h - k)² + 2 [a, h] + 2 [k, d] - [a, k] - [h, d] - [h, k]`. -/
theorem expProdDeriv₂_square_eq (a b c d : A) :
    List.expProdDeriv₂ [a, b, -c, -d] = 2 • (a * d - d * a) +
      ((b - d) - (c - a)) * ((b - d) - (c - a)) + 2 • (a * (b - d) - (b - d) * a) +
      2 • ((c - a) * d - d * (c - a)) - (a * (c - a) - (c - a) * a) -
      ((b - d) * d - d * (b - d)) - ((b - d) * (c - a) - (c - a) * (b - d)) := by
  simp only [List.expProdDeriv₂, List.sum_cons, List.sum_nil]
  noncomm_ring

/-- **The second-order term of a plaquette is `2 [a, d]` up to `24 r γ`** (CMP 99 (1985), 75,
(1.50)–(1.53), rs28): for `‖a‖, ‖b‖, ‖c‖, ‖d‖ ≤ r` and the covariant differences
`‖b - d‖, ‖c - a‖ ≤ γ`, every term of `expProdDeriv₂_square_eq` but `2 [a, d]` carries a
covariant difference. -/
theorem norm_expProdDeriv₂_square_sub_le {a b c d : A} {r γ : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (hc : ‖c‖ ≤ r) (hd : ‖d‖ ≤ r) (hh : ‖b - d‖ ≤ γ) (hk : ‖c - a‖ ≤ γ) :
    ‖List.expProdDeriv₂ [a, b, -c, -d] - 2 • (a * d - d * a)‖ ≤ 24 * r * γ := by
  have e : List.expProdDeriv₂ [a, b, -c, -d] - 2 • (a * d - d * a) =
      ((b - d) - (c - a)) * ((b - d) - (c - a)) + 2 • (a * (b - d) - (b - d) * a) +
      2 • ((c - a) * d - d * (c - a)) - (a * (c - a) - (c - a) * a) -
      ((b - d) * d - d * (b - d)) - ((b - d) * (c - a) - (c - a) * (b - d)) := by
    rw [expProdDeriv₂_square_eq]
    abel
  rw [e]
  have hr : 0 ≤ r := (norm_nonneg a).trans ha
  have hγ : 0 ≤ γ := (norm_nonneg _).trans hh
  have hh₂ : ‖b - d‖ ≤ 2 * r := (norm_sub_le b d).trans (by linarith)
  have hhk : ‖(b - d) - (c - a)‖ ≤ 2 * γ := (norm_sub_le _ _).trans (by linarith)
  have hhk' : ‖(b - d) - (c - a)‖ ≤ 4 * r :=
    (norm_sub_le _ _).trans (by linarith [norm_sub_le c a])
  have t₁ : ‖((b - d) - (c - a)) * ((b - d) - (c - a))‖ ≤ 8 * r * γ :=
    (norm_mul_le _ _).trans ((mul_le_mul hhk' hhk (norm_nonneg _) (by positivity)).trans_eq
      (by ring))
  have t₂ : ‖2 • (a * (b - d) - (b - d) * a)‖ ≤ 4 * r * γ := by
    refine norm_nsmul_le.trans ?_
    have := norm_commutator_le_of_le ha hh
    push_cast
    linarith
  have t₃ : ‖2 • ((c - a) * d - d * (c - a))‖ ≤ 4 * r * γ := by
    refine norm_nsmul_le.trans ?_
    have := norm_commutator_le_of_le hk hd
    push_cast
    linarith
  have t₄ := norm_commutator_le_of_le ha hk
  have t₅ := norm_commutator_le_of_le hh hd
  have t₆ := norm_commutator_le_of_le hh₂ hk
  have n₁ := norm_sub_le (((b - d) - (c - a)) * ((b - d) - (c - a)) +
    2 • (a * (b - d) - (b - d) * a) + 2 • ((c - a) * d - d * (c - a)) -
    (a * (c - a) - (c - a) * a) - ((b - d) * d - d * (b - d)))
    ((b - d) * (c - a) - (c - a) * (b - d))
  have n₂ := norm_sub_le (((b - d) - (c - a)) * ((b - d) - (c - a)) +
    2 • (a * (b - d) - (b - d) * a) + 2 • ((c - a) * d - d * (c - a)) -
    (a * (c - a) - (c - a) * a)) ((b - d) * d - d * (b - d))
  have n₃ := norm_sub_le (((b - d) - (c - a)) * ((b - d) - (c - a)) +
    2 • (a * (b - d) - (b - d) * a) + 2 • ((c - a) * d - d * (c - a)))
    (a * (c - a) - (c - a) * a)
  have n₄ := norm_add₃_le (a := ((b - d) - (c - a)) * ((b - d) - (c - a)))
    (b := 2 • (a * (b - d) - (b - d) * a)) (c := 2 • ((c - a) * d - d * (c - a)))
  linarith

/-- **Conjugation by `e^{-i y}` moves `Z = i T + R₂` by `4 r γ + 24 r³`**: for `‖y‖ ≤ r`,
`‖Z‖ ≤ 4 r`, `‖T‖ ≤ 2 γ`, `‖Z - i T‖ ≤ 8 r²` (`Unitary.norm_coe_expUnitary_neg_mul_mul_sub_le`
and the commutators `[y, T]`, `[y, Z - i T]`). -/
theorem norm_unitaryConj_expUnitary_neg_sub_le {y : selfAdjoint A} {Z T : A} {r γ : ℝ}
    (hy : ‖y‖ ≤ r) (hZ : ‖Z‖ ≤ 4 * r) (hT : ‖T‖ ≤ 2 * γ) (hZT : ‖Z - I • T‖ ≤ 8 * r ^ 2) :
    ‖unitaryConj (selfAdjoint.expUnitary (-y)) Z - Z‖ ≤ 4 * r * γ + 24 * r ^ 3 := by
  have hconj : unitaryConj (selfAdjoint.expUnitary (-y)) Z =
      (selfAdjoint.expUnitary (-y) : A) * Z * (selfAdjoint.expUnitary y : A) := by
    rw [unitaryConj_apply, ← Unitary.coe_star, Unitary.star_eq_inv, expUnitary_inv, neg_neg]
  have h₁ := Unitary.norm_coe_expUnitary_neg_mul_mul_sub_le y Z
  rw [← hconj] at h₁
  have hr : 0 ≤ r := (norm_nonneg y).trans hy
  have hy' : ‖(y : A)‖ ≤ r := hy
  have h₂ : ‖(y : A) * Z - Z * y‖ ≤ 4 * r * γ + 16 * r ^ 3 := by
    have e : (y : A) * Z - Z * y =
        I • ((y : A) * T - T * y) + ((y : A) * (Z - I • T) - (Z - I • T) * y) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    have c₁ := norm_commutator_le_of_le hy' hT
    have c₂ := norm_commutator_le_of_le hy' hZT
    linarith
  have h₃ : 2 * ‖y‖ ^ 2 * ‖Z‖ ≤ 8 * r ^ 3 := by
    have hy2 : ‖y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    have := mul_le_mul hy2 hZ (norm_nonneg _) (by positivity)
    linarith
  have e : unitaryConj (selfAdjoint.expUnitary (-y)) Z - Z =
      (unitaryConj (selfAdjoint.expUnitary (-y)) Z - Z + I • ((y : A) * Z - Z * y)) -
        I • ((y : A) * Z - Z * y) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  linarith

/-- **The two plaquettes of a link along `±ν`, in a C⋆-algebra** (the pair term of the basic
estimate, rs28 L7): let `s, s'` be the twisted holonomies of the plaquettes at `x` and `x - e ν`,
`S, S'` the background ones, `E, E'` the relative plaquettes with `s - S - (E - 1)` the background
curvature term (`≤ 4 r ε`), `T, T'` the covariant curls, `V, V'` the second-order terms with
leading parts `2 [a, d]`, `2 [a', d']`, `g` the background transport and `y` the twist of the
link `⟨x - e ν, ν⟩`, `u = e^{-i y}`. Then
`‖(s - S - i T) - Ad_g⁻¹ (Ad_u s' - S' - i T')‖ ≤ 32 r γ + 136 r³ / 3 + 10 r ε`. -/
theorem norm_pairTerm_sub_le {s S E T V a d s' S' E' T' V' a' d' : A} (g : unitary A)
    (y : selfAdjoint A) {r γ ε : ℝ}
    (hΔ : ‖s - S - (E - 1)‖ ≤ 4 * r * ε) (hΔ' : ‖s' - S' - (E' - 1)‖ ≤ 4 * r * ε)
    (hS' : ‖S' - 1‖ ≤ ε)
    (hR : ‖E - 1 - I • T + (2 : ℝ)⁻¹ • V‖ ≤ 32 / 3 * r ^ 3)
    (hR' : ‖E' - 1 - I • T' + (2 : ℝ)⁻¹ • V'‖ ≤ 32 / 3 * r ^ 3)
    (hR₂' : ‖E' - 1 - I • T'‖ ≤ 8 * r ^ 2) (hE' : ‖E' - 1‖ ≤ 4 * r) (hT' : ‖T'‖ ≤ 2 * γ)
    (hV : ‖V - 2 • (a * d - d * a)‖ ≤ 24 * r * γ)
    (hV' : ‖V' - 2 • (a' * d' - d' * a')‖ ≤ 24 * r * γ)
    (ha' : ‖a'‖ ≤ r) (hd : ‖d‖ ≤ r)
    (hga : ‖unitaryConj g a - a'‖ ≤ γ) (hgd : ‖unitaryConj g d - d'‖ ≤ γ) (hy : ‖y‖ ≤ r) :
    ‖(s - S - I • T) -
        unitaryConj g⁻¹ (unitaryConj (selfAdjoint.expUnitary (-y)) s' - S' - I • T')‖ ≤
      32 * r * γ + 136 / 3 * r ^ 3 + 10 * r * ε := by
  set u := selfAdjoint.expUnitary (-y) with hu_def
  have hr : 0 ≤ r := (norm_nonneg _).trans ha'
  have hu : ‖(u : A) - 1‖ ≤ r :=
    (Unitary.norm_expUnitary_sub_one_le (-y)).trans (by rw [norm_neg]; exact hy)
  -- the background plaquette moved by the transport: `≤ 2 r ε`
  have hK : ‖unitaryConj u S' - S'‖ ≤ 2 * r * ε := by
    have e : unitaryConj u S' - S' = unitaryConj u (S' - 1) - (S' - 1) := by
      rw [map_sub, unitaryConj_one]
      abel
    rw [e]
    refine (norm_unitaryConj_sub_le u (S' - 1)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hS' (norm_nonneg _)
      (by positivity)
  -- the relative plaquette moved by the transport: `≤ 4 r γ + 24 r³`
  have hC : ‖unitaryConj u (E' - 1) - (E' - 1)‖ ≤ 4 * r * γ + 24 * r ^ 3 :=
    norm_unitaryConj_expUnitary_neg_sub_le hy hE' hT' hR₂'
  -- the leading commutators across the link: `≤ 4 r γ`
  have hlead : ‖(a * d - d * a) - unitaryConj g⁻¹ (a' * d' - d' * a')‖ ≤ 4 * r * γ := by
    have e : (a * d - d * a) - unitaryConj g⁻¹ (a' * d' - d' * a') =
        unitaryConj g⁻¹ (unitaryConj g (a * d - d * a) - (a' * d' - d' * a')) := by
      rw [map_sub (unitaryConj g⁻¹) (unitaryConj g (a * d - d * a)) (a' * d' - d' * a'),
        unitaryConj_inv_unitaryConj]
    rw [e, norm_unitaryConj_apply, map_sub, unitaryConj_mul, unitaryConj_mul]
    have hq : ‖unitaryConj g d‖ ≤ r := by rw [norm_unitaryConj_apply]; exact hd
    have e₂ : unitaryConj g a * unitaryConj g d - unitaryConj g d * unitaryConj g a -
        (a' * d' - d' * a') =
        ((unitaryConj g a - a') * unitaryConj g d - unitaryConj g d * (unitaryConj g a - a')) +
          (a' * (unitaryConj g d - d') - (unitaryConj g d - d') * a') := by
      noncomm_ring
    rw [e₂]
    refine (norm_add_le _ _).trans ?_
    have c₁ := norm_commutator_le_of_le hga hq
    have c₂ := norm_commutator_le_of_le ha' hgd
    linarith
  -- the second-order terms across the link: `≤ 56 r γ`
  have hVV : ‖V - unitaryConj g⁻¹ V'‖ ≤ 56 * r * γ := by
    have e : V - unitaryConj g⁻¹ V' = (V - 2 • (a * d - d * a)) -
        unitaryConj g⁻¹ (V' - 2 • (a' * d' - d' * a')) +
        (((a * d - d * a) - unitaryConj g⁻¹ (a' * d' - d' * a')) +
          ((a * d - d * a) - unitaryConj g⁻¹ (a' * d' - d' * a'))) := by
      rw [map_sub (unitaryConj g⁻¹) V' (2 • (a' * d' - d' * a')),
        map_nsmul (unitaryConj g⁻¹) 2 (a' * d' - d' * a')]
      abel
    rw [e]
    have n₁ := norm_add_le ((V - 2 • (a * d - d * a)) -
      unitaryConj g⁻¹ (V' - 2 • (a' * d' - d' * a')))
      (((a * d - d * a) - unitaryConj g⁻¹ (a' * d' - d' * a')) +
        ((a * d - d * a) - unitaryConj g⁻¹ (a' * d' - d' * a')))
    have n₂ := norm_sub_le (V - 2 • (a * d - d * a))
      (unitaryConj g⁻¹ (V' - 2 • (a' * d' - d' * a')))
    have n₃ := norm_add_le ((a * d - d * a) - unitaryConj g⁻¹ (a' * d' - d' * a'))
      ((a * d - d * a) - unitaryConj g⁻¹ (a' * d' - d' * a'))
    rw [norm_unitaryConj_apply] at n₂
    linarith
  -- assemble
  have e₁ : unitaryConj u s' - S' - I • T' = (unitaryConj u S' - S') +
      unitaryConj u (s' - S' - (E' - 1)) + (unitaryConj u (E' - 1) - (E' - 1)) +
      (E' - 1 - I • T' + (2 : ℝ)⁻¹ • V') - (2 : ℝ)⁻¹ • V' := by
    simp only [map_sub, unitaryConj_one]
    abel
  have e₂ : (s - S - I • T) - unitaryConj g⁻¹ (unitaryConj u s' - S' - I • T') =
      (s - S - (E - 1)) + (E - 1 - I • T + (2 : ℝ)⁻¹ • V) -
        unitaryConj g⁻¹ (unitaryConj u S' - S') -
        unitaryConj g⁻¹ (unitaryConj u (s' - S' - (E' - 1))) -
        unitaryConj g⁻¹ (unitaryConj u (E' - 1) - (E' - 1)) -
        unitaryConj g⁻¹ (E' - 1 - I • T' + (2 : ℝ)⁻¹ • V') -
        (2 : ℝ)⁻¹ • (V - unitaryConj g⁻¹ V') := by
    rw [e₁]
    simp only [map_sub, map_add, map_smul, smul_sub]
    abel
  rw [e₂]
  have n₁ := norm_sub_le ((s - S - (E - 1)) + (E - 1 - I • T + (2 : ℝ)⁻¹ • V) -
    unitaryConj g⁻¹ (unitaryConj u S' - S') -
    unitaryConj g⁻¹ (unitaryConj u (s' - S' - (E' - 1))) -
    unitaryConj g⁻¹ (unitaryConj u (E' - 1) - (E' - 1)) -
    unitaryConj g⁻¹ (E' - 1 - I • T' + (2 : ℝ)⁻¹ • V')) ((2 : ℝ)⁻¹ • (V - unitaryConj g⁻¹ V'))
  have n₂ := norm_sub_le ((s - S - (E - 1)) + (E - 1 - I • T + (2 : ℝ)⁻¹ • V) -
    unitaryConj g⁻¹ (unitaryConj u S' - S') -
    unitaryConj g⁻¹ (unitaryConj u (s' - S' - (E' - 1))) -
    unitaryConj g⁻¹ (unitaryConj u (E' - 1) - (E' - 1)))
    (unitaryConj g⁻¹ (E' - 1 - I • T' + (2 : ℝ)⁻¹ • V'))
  have n₃ := norm_sub_le ((s - S - (E - 1)) + (E - 1 - I • T + (2 : ℝ)⁻¹ • V) -
    unitaryConj g⁻¹ (unitaryConj u S' - S') -
    unitaryConj g⁻¹ (unitaryConj u (s' - S' - (E' - 1))))
    (unitaryConj g⁻¹ (unitaryConj u (E' - 1) - (E' - 1)))
  have n₄ := norm_sub_le ((s - S - (E - 1)) + (E - 1 - I • T + (2 : ℝ)⁻¹ • V) -
    unitaryConj g⁻¹ (unitaryConj u S' - S'))
    (unitaryConj g⁻¹ (unitaryConj u (s' - S' - (E' - 1))))
  have n₅ := norm_sub_le ((s - S - (E - 1)) + (E - 1 - I • T + (2 : ℝ)⁻¹ • V))
    (unitaryConj g⁻¹ (unitaryConj u S' - S'))
  have n₆ := norm_add_le (s - S - (E - 1)) (E - 1 - I • T + (2 : ℝ)⁻¹ • V)
  rw [norm_unitaryConj_apply] at n₂ n₃ n₄ n₅
  rw [norm_unitaryConj_apply] at n₄
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at n₁
  linarith

end Algebra

/-! ### One plaquette of a twisted field -/

section Plaquette

variable [AddCommGroup X] (e : ι → X)

/-- **A twisted plaquette with the background curvature separated** (rs28 L7): for
`U = e^{i Y} W`, `U(∂p) = P W(∂p) Q` with `P = e^{i y₁} e^{i Ad_{w₁} y₂}` and
`Q = e^{-i Ad_{w₄} y₃} e^{-i y₄}`, where `y₁, …, y₄` and `w₁, …, w₄` are the twists and the
transports of `W` on the four links of the square at `z` spanned by `α` then `β`. -/
theorem squareHolonomy_twistField (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) (z : X) (α β : ι) :
    squareHolonomy e (twistField W Y) z α β =
      selfAdjoint.expUnitary (Y ⟨z, α⟩) *
          selfAdjoint.expUnitary (selfAdjoint.unitaryConjLinear (W ⟨z, α⟩) (Y ⟨z + e α, β⟩)) *
        squareHolonomy e W z α β *
        (selfAdjoint.expUnitary (-selfAdjoint.unitaryConjLinear (W ⟨z, β⟩) (Y ⟨z + e β, α⟩)) *
          selfAdjoint.expUnitary (-Y ⟨z, β⟩)) := by
  have hconj (u : unitary A) (x : selfAdjoint A) :
      selfAdjoint.expUnitary (selfAdjoint.unitaryConjLinear u x) =
        u * selfAdjoint.expUnitary x * u⁻¹ := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    ext
    simp only [selfAdjoint.expUnitary_coe, Submonoid.coe_mul, ← Unitary.star_eq_inv,
      Unitary.coe_star, selfAdjoint.coe_unitaryConjLinear_apply]
    rw [show I • ((u : A) * x * star (u : A)) = (u : A) * (I • (x : A)) * star (u : A) by
      rw [mul_smul_comm, smul_mul_assoc]]
    exact NormedSpace.exp_units_conj (Unitary.toUnits u) _
  rw [← expUnitary_inv, ← expUnitary_inv, hconj, hconj]
  simp only [squareHolonomy, twistField]
  group

/-- **One twisted plaquette to third order** (CMP 99 (1985), 75, (1.47)–(1.53), rs28 L7): for
the square at `z` spanned by `α` then `β`, with the twists `‖y₁‖, …, ‖y₄‖ ≤ r` on its links, its
two covariant differences `|ξ| ‖∇_α Y_β(z)‖, |ξ| ‖∇_β Y_α(z)‖ ≤ γ` and the background plaquette
within `ε` of `1`, there are the relative plaquette `E = P Q` and the second-order term `V` with:
`‖U(∂p) - W(∂p) - (E - 1)‖ ≤ 4 r ε`, `‖E - 1 - i T‖ ≤ 8 r²`, `‖E - 1‖ ≤ 4 r`,
`‖E - 1 - i T + V / 2‖ ≤ 32 r³ / 3`, `‖V - 2 [y₁, y₄]‖ ≤ 24 r γ` and `‖T‖ ≤ 2 γ`, `T` the
covariant curl (`covariantSquareCurl`). -/
theorem exists_squareHolonomy_twistField_expansion (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) {ξ : ℝ} (hξ : ξ ≠ 0) (z : X) (α β : ι) {r γ ε : ℝ}
    (h₁ : ‖(Y ⟨z, α⟩ : A)‖ ≤ r) (h₂ : ‖(Y ⟨z + e α, β⟩ : A)‖ ≤ r)
    (h₃ : ‖(Y ⟨z + e β, α⟩ : A)‖ ≤ r) (h₄ : ‖(Y ⟨z, β⟩ : A)‖ ≤ r)
    (hh : |ξ| * ‖covariantGrad e ξ W (fun l ↦ (Y l : A)) α ⟨z, β⟩‖ ≤ γ)
    (hk : |ξ| * ‖covariantGrad e ξ W (fun l ↦ (Y l : A)) β ⟨z, α⟩‖ ≤ γ)
    (hS : ‖((squareHolonomy e W z α β : unitary A) : A) - 1‖ ≤ ε) :
    ∃ E V : A,
      ‖((squareHolonomy e (twistField W Y) z α β : unitary A) : A) -
          ((squareHolonomy e W z α β : unitary A) : A) - (E - 1)‖ ≤ 4 * r * ε ∧
      ‖E - 1 - I • covariantSquareCurl e W (fun l ↦ (Y l : A)) z α β‖ ≤ 8 * r ^ 2 ∧
      ‖E - 1‖ ≤ 4 * r ∧
      ‖E - 1 - I • covariantSquareCurl e W (fun l ↦ (Y l : A)) z α β + (2 : ℝ)⁻¹ • V‖ ≤
        32 / 3 * r ^ 3 ∧
      ‖V - 2 • ((Y ⟨z, α⟩ : A) * Y ⟨z, β⟩ - Y ⟨z, β⟩ * Y ⟨z, α⟩)‖ ≤ 24 * r * γ ∧
      ‖covariantSquareCurl e W (fun l ↦ (Y l : A)) z α β‖ ≤ 2 * γ := by
  obtain ⟨b, hb_def⟩ : ∃ b : selfAdjoint A,
      b = selfAdjoint.unitaryConjLinear (W ⟨z, α⟩) (Y ⟨z + e α, β⟩) := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : selfAdjoint A,
      c = selfAdjoint.unitaryConjLinear (W ⟨z, β⟩) (Y ⟨z + e β, α⟩) := ⟨_, rfl⟩
  have hfac := squareHolonomy_twistField e W Y z α β
  rw [← hb_def, ← hc_def] at hfac
  have hbA : (b : A) = unitaryConj (W ⟨z, α⟩) (Y ⟨z + e α, β⟩ : A) := by
    rw [hb_def, selfAdjoint.coe_unitaryConjLinear_apply, unitaryConj_apply]
  have hcA : (c : A) = unitaryConj (W ⟨z, β⟩) (Y ⟨z + e β, α⟩ : A) := by
    rw [hc_def, selfAdjoint.coe_unitaryConjLinear_apply, unitaryConj_apply]
  have hb : ‖(b : A)‖ ≤ r := by rw [hbA, norm_unitaryConj_apply]; exact h₂
  have hc : ‖(c : A)‖ ≤ r := by rw [hcA, norm_unitaryConj_apply]; exact h₃
  have hr : 0 ≤ r := (norm_nonneg _).trans h₁
  -- the two covariant differences
  have hh' : ‖(b : A) - Y ⟨z, β⟩‖ ≤ γ := by
    have h := smul_covariantGrad e hξ W (fun l ↦ (Y l : A)) α ⟨z, β⟩
    dsimp only at h
    rw [hbA, ← h, norm_smul, Real.norm_eq_abs]
    exact hh
  have hk' : ‖(c : A) - Y ⟨z, α⟩‖ ≤ γ := by
    have h := smul_covariantGrad e hξ W (fun l ↦ (Y l : A)) β ⟨z, α⟩
    dsimp only at h
    rw [hcA, ← h, norm_smul, Real.norm_eq_abs]
    exact hk
  -- the curl
  have hT : covariantSquareCurl e W (fun l ↦ (Y l : A)) z α β =
      (Y ⟨z, α⟩ : A) + b - c - Y ⟨z, β⟩ := by
    rw [covariantSquareCurl_apply, hbA, hcA]
  have hTn : ‖covariantSquareCurl e W (fun l ↦ (Y l : A)) z α β‖ ≤ 2 * γ := by
    rw [hT, show (Y ⟨z, α⟩ : A) + b - c - Y ⟨z, β⟩ = ((b : A) - Y ⟨z, β⟩) - ((c : A) - Y ⟨z, α⟩)
      by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  -- the relative plaquette as a product of four unitary exponentials
  have hprod : ((([Y ⟨z, α⟩, b, -c, -Y ⟨z, β⟩].map selfAdjoint.expUnitary).prod :
      unitary A) : A) = ((selfAdjoint.expUnitary (Y ⟨z, α⟩) * selfAdjoint.expUnitary b *
        (selfAdjoint.expUnitary (-c) * selfAdjoint.expUnitary (-Y ⟨z, β⟩)) : unitary A) : A) := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  have hsum : (([Y ⟨z, α⟩, b, -c, -Y ⟨z, β⟩].sum : selfAdjoint A) : A) =
      covariantSquareCurl e W (fun l ↦ (Y l : A)) z α β := by
    rw [hT]
    simp only [List.sum_cons, List.sum_nil, AddMemClass.coe_add, NegMemClass.coe_neg, add_zero]
    abel
  have hD : List.expProdDeriv₂ ([Y ⟨z, α⟩, b, -c, -Y ⟨z, β⟩].map
      fun x : selfAdjoint A ↦ I • (x : A)) =
      -List.expProdDeriv₂ [(Y ⟨z, α⟩ : A), (b : A), -(c : A), -(Y ⟨z, β⟩ : A)] := by
    rw [← expProdDeriv₂_map_I_smul]
    simp only [List.map_cons, List.map_nil, NegMemClass.coe_neg]
  have h₁' : ‖Y ⟨z, α⟩‖ ≤ r := h₁
  have h₄' : ‖Y ⟨z, β⟩‖ ≤ r := h₄
  have hb' : ‖b‖ ≤ r := hb
  have hc' : ‖c‖ ≤ r := hc
  have hσ : ([Y ⟨z, α⟩, b, -c, -Y ⟨z, β⟩].map (‖·‖)).sum ≤ 4 * r := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_neg, add_zero]
    linarith
  have hσ0 : 0 ≤ ([Y ⟨z, α⟩, b, -c, -Y ⟨z, β⟩].map (‖·‖)).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_neg, add_zero]
    positivity
  obtain ⟨hE₂, hE₁⟩ := Unitary.norm_coe_list_prod_expUnitary_sub_one_sub_le
    [Y ⟨z, α⟩, b, -c, -Y ⟨z, β⟩]
  have hE₃ := Unitary.norm_coe_list_prod_expUnitary_sub_taylor_le [Y ⟨z, α⟩, b, -c, -Y ⟨z, β⟩]
  rw [hprod, hsum] at hE₂ hE₃
  rw [hprod] at hE₁
  rw [hD, smul_neg, sub_neg_eq_add] at hE₃
  set P : unitary A := selfAdjoint.expUnitary (Y ⟨z, α⟩) * selfAdjoint.expUnitary b with hP
  set Q : unitary A := selfAdjoint.expUnitary (-c) * selfAdjoint.expUnitary (-Y ⟨z, β⟩) with hQ
  refine ⟨((P * Q : unitary A) : A),
    List.expProdDeriv₂ [(Y ⟨z, α⟩ : A), (b : A), -(c : A), -(Y ⟨z, β⟩ : A)], ?_, ?_, ?_, ?_,
    norm_expProdDeriv₂_square_sub_le h₁ hb hc h₄ hh' hk', hTn⟩
  · -- the background curvature: `P S Q - S - (P Q - 1) = (P - 1)(S - 1) Q + (S - 1)(Q - 1)`
    rw [hfac]
    have hP1 : ‖(P : A) - 1‖ ≤ 2 * r := by
      rw [hP, Submonoid.coe_mul,
        show ((selfAdjoint.expUnitary (Y ⟨z, α⟩) : unitary A) : A) *
          (selfAdjoint.expUnitary b : A) - 1 =
          ((selfAdjoint.expUnitary (Y ⟨z, α⟩) : A) - 1) * (selfAdjoint.expUnitary b : A) +
            ((selfAdjoint.expUnitary b : A) - 1) by noncomm_ring]
      refine (norm_add_le _ _).trans ?_
      rw [CStarRing.norm_mul_coe_unitary]
      linarith [Unitary.norm_expUnitary_sub_one_le (Y ⟨z, α⟩), Unitary.norm_expUnitary_sub_one_le b]
    have hQ1 : ‖(Q : A) - 1‖ ≤ 2 * r := by
      rw [hQ, Submonoid.coe_mul,
        show ((selfAdjoint.expUnitary (-c) : unitary A) : A) *
          (selfAdjoint.expUnitary (-Y ⟨z, β⟩) : A) - 1 =
          ((selfAdjoint.expUnitary (-c) : A) - 1) * (selfAdjoint.expUnitary (-Y ⟨z, β⟩) : A) +
            ((selfAdjoint.expUnitary (-Y ⟨z, β⟩) : A) - 1) by noncomm_ring]
      refine (norm_add_le _ _).trans ?_
      rw [CStarRing.norm_mul_coe_unitary]
      have := Unitary.norm_expUnitary_sub_one_le (-c)
      have := Unitary.norm_expUnitary_sub_one_le (-Y ⟨z, β⟩)
      rw [norm_neg] at *
      linarith
    obtain ⟨S, hSS⟩ : ∃ S : unitary A, S = squareHolonomy e W z α β := ⟨_, rfl⟩
    rw [← hSS] at hS ⊢
    simp only [Submonoid.coe_mul]
    rw [show (P : A) * (S : A) * Q - (S : A) - ((P : A) * Q - 1) =
        ((P : A) - 1) * ((S : A) - 1) * Q + ((S : A) - 1) * ((Q : A) - 1) by noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mul_coe_unitary]
    have hε : 0 ≤ ε := (norm_nonneg _).trans hS
    have t₁ := (norm_mul_le ((P : A) - 1) ((S : A) - 1)).trans
      (mul_le_mul hP1 hS (norm_nonneg _) (by positivity))
    have t₂ := (norm_mul_le ((S : A) - 1) ((Q : A) - 1)).trans
      (mul_le_mul hS hQ1 (norm_nonneg _) hε)
    linarith
  · exact hE₂.trans (by nlinarith [pow_le_pow_left₀ hσ0 hσ 2])
  · exact hE₁.trans hσ
  · exact hE₃.trans (by nlinarith [pow_le_pow_left₀ hσ0 hσ 3])

/-- **The two plaquettes of a link along `±ν`** (the pair term of the basic estimate, rs28 L7):
for the squares at `x` and `x - e ν` spanned by `α` then `β`, with the twists at most `r` on the
links with an end point among `x, x + e α, x + e β, x - e ν, x - e ν + e α, x - e ν + e β`, the
covariant differences at most `γ` there and the two background plaquettes within `ε` of `1`, the
twisted pair `U(∂p) - Ad_{U(x - e ν, ν)}⁻¹ U(∂p₋)` minus the background pair minus `i` times the
pair of covariant curls is at most `32 r γ + 136 r³ / 3 + 10 r ε`. -/
theorem norm_pairTerm_twistField_sub_le (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) {ξ : ℝ} (hξ : ξ ≠ 0) (x : X) (α β ν : ι) {Ξ : Set X}
    (hx : x ∈ Ξ) (hxα : x + e α ∈ Ξ) (hxβ : x + e β ∈ Ξ) (hx' : x - e ν ∈ Ξ)
    (hx'α : x - e ν + e α ∈ Ξ) (hx'β : x - e ν + e β ∈ Ξ) {r γ ε : ℝ}
    (hY : ∀ l : LatticeLink X ι, l.site ∈ Ξ → ‖(Y l : A)‖ ≤ r)
    (hg : ∀ (ν' : ι) (l : LatticeLink X ι), l.site ∈ Ξ →
      |ξ| * ‖covariantGrad e ξ W (fun l ↦ (Y l : A)) ν' l‖ ≤ γ)
    (hS : ‖((squareHolonomy e W x α β : unitary A) : A) - 1‖ ≤ ε)
    (hS' : ‖((squareHolonomy e W (x - e ν) α β : unitary A) : A) - 1‖ ≤ ε) :
    ‖((squareHolonomy e (twistField W Y) x α β : unitary A) : A) -
          unitaryConj (twistField W Y ⟨x - e ν, ν⟩)⁻¹
            ((squareHolonomy e (twistField W Y) (x - e ν) α β : unitary A) : A) -
        (((squareHolonomy e W x α β : unitary A) : A) -
          unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ ((squareHolonomy e W (x - e ν) α β : unitary A) : A)) -
        I • (covariantSquareCurl e W (fun l ↦ (Y l : A)) x α β -
          unitaryConj (W ⟨x - e ν, ν⟩)⁻¹
            (covariantSquareCurl e W (fun l ↦ (Y l : A)) (x - e ν) α β))‖ ≤
      32 * r * γ + 136 / 3 * r ^ 3 + 10 * r * ε := by
  obtain ⟨E, V, hΔ, -, -, hR, hV, -⟩ := exists_squareHolonomy_twistField_expansion e W Y hξ x α β
    (hY _ hx) (hY _ hxα) (hY _ hxβ) (hY _ hx) (hg _ _ hx) (hg _ _ hx) hS
  obtain ⟨E', V', hΔ', hR₂', hE', hR', hV', hT'⟩ := exists_squareHolonomy_twistField_expansion e
    W Y hξ (x - e ν) α β (hY _ hx') (hY _ hx'α) (hY _ hx'β) (hY _ hx') (hg _ _ hx') (hg _ _ hx')
    hS'
  have hgrad (μ' : ι) :
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, μ'⟩ : A) - Y ⟨x - e ν, μ'⟩‖ ≤ γ := by
    have h := smul_covariantGrad e hξ W (fun l ↦ (Y l : A)) ν ⟨x - e ν, μ'⟩
    dsimp only at h
    rw [sub_add_cancel] at h
    rw [← h, norm_smul, Real.norm_eq_abs]
    exact hg _ _ hx'
  have hU (z : A) : unitaryConj (twistField W Y ⟨x - e ν, ν⟩)⁻¹ z =
      unitaryConj (W ⟨x - e ν, ν⟩)⁻¹
        (unitaryConj (selfAdjoint.expUnitary (-Y ⟨x - e ν, ν⟩)) z) := by
    simp only [twistField, mul_inv_rev, expUnitary_inv, unitaryConj_mul_apply]
  rw [hU]
  have key := norm_pairTerm_sub_le (W ⟨x - e ν, ν⟩) (Y ⟨x - e ν, ν⟩) hΔ hΔ' hS' hR hR' hR₂' hE'
    hT' hV hV' (hY _ hx') (hY _ hx) (hgrad α) (hgrad β) (hY _ hx')
  refine le_of_eq_of_le (congrArg norm ?_) key
  simp only [map_sub, unitaryConj_I_smul, smul_sub]
  abel

/-- **The basic estimate (1.54) of CMP 99a at the printed constants, corrected local form**
(T. Bałaban, CMP 99 (1985), 75, (1.54), journal p. 85; the input (L7) of CMP 102b §F;
Divergences CMP99a-1.54): let `U = e^{i Y} W` (`twistField`, `Y = η A`), and let `Ξ` contain the
sites `x, x + e μ, x ± e ν, x + e μ - e ν` of the complete stencil of the link `l = ⟨x, μ⟩`. If on
the links with site in `Ξ` the twist is at most `r`, `|η|` times its covariant differences at most
`γ`, and the background plaquettes with site in `Ξ` are within `ε ≥ 0` of `1`, then
`‖D⋆∂U(l) - D⋆∂W(l) - i η² D⋆_W D_W A(l)‖ ≤ η⁻¹ d (36 r γ + 50 r³ + 10 r ε)`, `d = |ι|`
(`plaquetteDivergence`, `curlAdjointCurl`). With `r = α₂ η (L^j η)⁻¹`, `γ = η² |∇A|`,
`ε = α₀ η² (L^j η)⁻²` the right side is Bałaban's
`36 d α₂ (L^j η)⁻¹ |∇A| η² + 50 d α₂³ (L^j η)⁻³ η² + 10 d α₀ α₂ (L^j η)⁻³ η²`. The literal reading
with the bounds only on the bonds meeting `Ω_j` is false at the boundary (rs28 `l7.md`). -/
theorem norm_plaquetteDivergence_twistField_sub_sub_le [Fintype ι] [LinearOrder ι]
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A) {ξ : ℝ}
    (hξ : 0 < ξ) (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    {r γ ε : ℝ} (hε : 0 ≤ ε) (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖(Y l' : A)‖ ≤ r)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      |ξ| * ‖covariantGrad e ξ W (fun l ↦ (Y l : A)) ν l'‖ ≤ γ)
    (hW : ∀ p : LatticePlaquette X ι, p.site ∈ Ξ →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ ε) :
    ‖plaquetteDivergence e ξ (twistField W Y) l - plaquetteDivergence e ξ W l -
        I • ((ξ ^ 2) • curlAdjointCurl e W ξ (fun l ↦ (Y l : A)) l)‖ ≤
      ξ⁻¹ * (Fintype.card ι * (36 * r * γ + 50 * r ^ 3 + 10 * r * ε)) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (hY l (hΞ l.dir).1)
  have hγ : 0 ≤ γ :=
    (mul_nonneg (abs_nonneg ξ) (norm_nonneg _)).trans (hg l.dir l (hΞ l.dir).1)
  have hK0 : 0 ≤ 32 * r * γ + 136 / 3 * r ^ 3 + 10 * r * ε := by positivity
  have hsc (v : A) : I • ((ξ ^ 2) • ((ξ ^ 3)⁻¹ • v)) = ξ⁻¹ • (I • v) := by
    rw [smul_smul, show ξ ^ 2 * (ξ ^ 3)⁻¹ = ξ⁻¹ by
      rw [pow_succ ξ 2, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hξ.ne'), one_mul],
      smul_comm]
  rw [plaquetteDivergence_eq_covariantCurlAdjoint, plaquetteDivergence_eq_covariantCurlAdjoint,
    covariantCurlAdjoint_apply, covariantCurlAdjoint_apply, curlAdjointCurl_eq, hsc,
    ← smul_sub, ← smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hξ.le)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
    (g := fun _ : ι ↦ 32 * r * γ + 136 / 3 * r ^ 3 + 10 * r * ε) fun ν _ ↦ ?_))
    (inv_nonneg.2 hξ.le)).trans ?_
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hΞ ν
    have s₁ : l.site - e ν + e l.dir ∈ Ξ := by
      rwa [show l.site - e ν + e l.dir = l.site + e l.dir - e ν by abel]
    have s₂ : l.site - e ν + e ν ∈ Ξ := by rwa [sub_add_cancel]
    rcases lt_trichotomy ν l.dir with h | rfl | h
    · have key := norm_pairTerm_twistField_sub_le e W Y hξ.ne' l.site ν l.dir ν h₁ h₃ h₂ h₄ s₂
        s₁ hY hg (hW ⟨l.site, ν, l.dir, h⟩ h₁) (hW ⟨l.site - e ν, ν, l.dir, h⟩ h₄)
      simp only [skewPlaquette, dite_eq_right (not_lt.2 h.le), dite_eq_left h, plaquetteHolonomy]
      rw [covariantSquareCurl_swap e W _ l.site ν l.dir,
        covariantSquareCurl_swap e W _ (l.site - e ν) ν l.dir]
      refine le_of_eq_of_le ?_ key
      rw [← norm_neg]
      congr 1
      simp only [map_neg, smul_sub, smul_neg]
      abel
    · simpa [skewPlaquette] using hK0
    · have key := norm_pairTerm_twistField_sub_le e W Y hξ.ne' l.site l.dir ν ν h₁ h₂ h₃ h₄ s₁
        s₂ hY hg (hW ⟨l.site, l.dir, ν, h⟩ h₁) (hW ⟨l.site - e ν, l.dir, ν, h⟩ h₄)
      simp only [skewPlaquette, dite_eq_left h, plaquetteHolonomy]
      exact key
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hK : 32 * r * γ + 136 / 3 * r ^ 3 + 10 * r * ε ≤ 36 * r * γ + 50 * r ^ 3 + 10 * r * ε := by
      nlinarith [mul_nonneg hr hγ, pow_nonneg hr 3]
    gcongr

/-- **CMP 102b (168): the current of a regular flat twist** (T. Bałaban, CMP 102 (1985), 277,
(168), F.md:167, from CMP 99a (1.54) at `U₀ = 1`): for `U₁ = e^{i η A}` (`twistField 1 Y`,
`Y = η A`) with `|A| ≤ ε' ℓ⁻¹`, `|∇A| ≤ ε' ℓ⁻²` and `|∂⋆∂A| ≤ ε' ℓ⁻³` (`curlAdjointCurl` at the
flat background) on the complete stencil of the link, `ℓ = L^j η > 0` and `ε' ≤ 1`,
`|D⋆_{U₁} ∂U₁| ≤ η² ℓ⁻³ (ε' + 86 d ε'²)`: Bałaban's `ε' + 86 d ε'²` in the normalisation
`η² (L^j η)⁻³` of CMP 102b (2). -/
theorem norm_plaquetteDivergence_twistField_one_le [Fintype ι] [LinearOrder ι]
    (Y : LatticeLink X ι → selfAdjoint A) {ξ : ℝ} (hξ : 0 < ξ) (l : LatticeLink X ι)
    {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    {ℓ ε' : ℝ} (hℓ : 0 < ℓ) (hε' : ε' ≤ 1)
    (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖(Y l' : A)‖ ≤ ξ * (ε' / ℓ))
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      |ξ| * ‖covariantGrad e ξ (1 : LatticeLink X ι → unitary A) (fun l ↦ (Y l : A)) ν l'‖ ≤
        ξ ^ 2 * (ε' / ℓ ^ 2))
    (hc : ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) ξ (fun l ↦ (Y l : A)) l‖ ≤
      ε' / ℓ ^ 3) :
    ‖plaquetteDivergence e ξ (twistField 1 Y) l‖ ≤
      ξ ^ 2 / ℓ ^ 3 * (ε' + 86 * Fintype.card ι * ε' ^ 2) := by
  have hε'0 : 0 ≤ ε' := by
    have h := (norm_nonneg _).trans (hY l (hΞ l.dir).1)
    have h' : 0 ≤ ε' / ℓ := (mul_nonneg_iff_of_pos_left hξ).1 h
    have := mul_nonneg h' hℓ.le
    rwa [div_mul_cancel₀ _ hℓ.ne'] at this
  have key := norm_plaquetteDivergence_twistField_sub_sub_le e 1 Y hξ l hΞ le_rfl hY hg
    (fun p _ ↦ by simp [plaquetteHolonomy, squareHolonomy])
  have h0 : plaquetteDivergence e ξ (1 : LatticeLink X ι → unitary A) l = 0 := by
    simp [plaquetteDivergence_apply, squareHolonomy]
  rw [h0, sub_zero] at key
  have hcc : ‖I • ((ξ ^ 2) • curlAdjointCurl e (1 : LatticeLink X ι → unitary A) ξ
      (fun l ↦ (Y l : A)) l)‖ ≤ ξ ^ 2 * (ε' / ℓ ^ 3) := by
    rw [norm_smul, Complex.norm_I, one_mul, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have htri := norm_add_le (plaquetteDivergence e ξ (twistField 1 Y) l -
    I • ((ξ ^ 2) • curlAdjointCurl e (1 : LatticeLink X ι → unitary A) ξ (fun l ↦ (Y l : A)) l))
    (I • ((ξ ^ 2) • curlAdjointCurl e (1 : LatticeLink X ι → unitary A) ξ
      (fun l ↦ (Y l : A)) l))
  rw [sub_add_cancel] at htri
  have e₁ : ξ⁻¹ * (Fintype.card ι * (36 * (ξ * (ε' / ℓ)) * (ξ ^ 2 * (ε' / ℓ ^ 2)) +
      50 * (ξ * (ε' / ℓ)) ^ 3 + 10 * (ξ * (ε' / ℓ)) * 0)) =
      ξ ^ 2 / ℓ ^ 3 * (Fintype.card ι * (36 * ε' ^ 2 + 50 * ε' ^ 3)) := by
    field_simp
    ring
  have e₂ : ξ ^ 2 * (ε' / ℓ ^ 3) = ξ ^ 2 / ℓ ^ 3 * ε' := by ring
  rw [e₁] at key
  rw [e₂] at hcc
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h3 : ε' ^ 3 ≤ ε' ^ 2 := pow_le_pow_of_le_one hε'0 hε' (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h3 hd
  have hin : (Fintype.card ι : ℝ) * (36 * ε' ^ 2 + 50 * ε' ^ 3) + ε' ≤
      ε' + 86 * Fintype.card ι * ε' ^ 2 := by nlinarith
  have hpos : 0 ≤ ξ ^ 2 / ℓ ^ 3 := by positivity
  have := mul_le_mul_of_nonneg_left hin hpos
  rw [mul_add] at this
  linarith

end Plaquette

end LatticeGauge
