/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurl
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.RegularPair
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProdInverse
public import GibbsMeasure.Mathlib.Analysis.Complex.Schwarz
public import GibbsMeasure.Mathlib.Analysis.Complex.Liouville

/-!
# The local current remainder: complex increments, unitary and complex backgrounds

rs19 §15.6, (J13)–(J14) ([CA] I:10362–10515). At a unitary background `W`, a complex
(`𝔤^c`-valued) increment `Z` gives the configuration `exp (i Z) W` with values in the units
(`expField Z * (Unitary.toUnits ∘ W)`), and its holomorphic current (`current` at `Aˣ`).

* `covPathGens`: the covariant generators of a word (`covStepGen` of each step transported by `W`
  along the earlier steps), whose sum is the linearised transport `covPathSum`;
  `coe_pathHolonomy_expField_mul`: the transport of `exp (i Z) W` along a word is
  `exp (i g₁) ⋯ exp (i gₘ) W_w`, and its inverse `W_w⁻¹ exp (-i gₘ) ⋯ exp (-i g₁)`. These hold at
  a background in any group `Γ` acting by left multiplication (the units: rs19 §31 (R4-38)),
  `W_w` read as `W_w • 1` (`coe_pathHolonomy_expField_mul_smul`, `_smul_inv`, through
  `smul_one_mul_prod_exp`, Mathlib's `exp_units_conj`), and so does the imaginary-part identity
  `unitsImPart_pathHolonomy_expField_mul_sub_smul`; the unitary statements are their instances.
* `norm_coe_pathHolonomy_expField_mul_smul_sub_le` (rs19 §31.1, the cubic term of (R4-38)): the
  transport of `exp (i Z) W` along a word is `(1 + i ∑ gₖ - f''(0) / 2) (W_w • 1)` up to
  `R^m (e^σ - 1 - σ - σ² / 2)`, `σ = ∑ ‖Z‖` over its `m` links, `‖W^{±1} • 1‖ ≤ R` there: the
  remainder of the factors `exp (± i Z) W^{±1}` themselves, whose second-order parts are those of
  the generators by the transport identity (`List.norm_sub_mul_taylor_mul_le_of_forall_eq`); the
  inverse: `norm_coe_pathHolonomy_expField_mul_smul_inv_sub_le`.
* `norm_stapleImRemainder_add_le` (rs19 Steps 2–4): the holomorphic imaginary parts
  `(2i)⁻¹ (V - V⁻¹)` of the two staples of a link along `±ν`, minus those of `W` and the
  linearised transports, add up to at most
  `(64/3) r³ e^{4r} + (8 r + 16 r² e^{4r}) ε + 2 r γ + 14 r δ + 6 δ²`, `δ = γ + 2 ε r`: the
  squares cancel between the product and its inverse
  (`List.exists_two_I_inv_smul_prod_exp_mul_sub`), the commutators `[a, c]` of the two staples
  cancel to a covariant difference (the opposite-side cancellation), the cubic tail is
  `σ³ e^σ / 6` at every `σ`, not only `σ ≤ 1`. The remainder `stapleImRemainder` takes the
  transport in any group acting by left multiplication (unitary or units); at complex transports
  with `‖S^{±1}‖ ≤ R`, `1 ≤ R` (rs19 §31 (R4-38)), the same estimate holds with `r` replaced by
  `R² r` in the two Taylor terms (`(64/3) r³ e^{4r}`, `(8 r + 16 r² e^{4r}) ε`) and
  `δ = γ + 2 R ε r`
  (`norm_stapleImRemainder_add_le_of_norm_smul_one_le`); the unitary one is its case `R = 1`.
* `norm_current_expField_mul_sub_sub_le`: **the basic estimate (1.54) for complex
  increments**, `‖𝐉(exp (i Z) W) - J(W) - π ξ⁻³ ∑ h(Z)‖ ≤ |ξ|⁻³ ‖π‖ (d - 1) K`; the staples along
  the link itself contribute `0`.
* `currentRemainder` (`F(W, Z)` of rs19 (J6), [CA]'s (W9)): `𝐉(exp (i Z) W) - J(W) - ξ⁻³ D⋆(T Z)`;
  `norm_currentRemainder_le` adds (J10) (`CurlAdjointCurl.lean`).
* **(J13)** `norm_currentRemainder_le_scaled`: for `0 < η ≤ ℓ`, `‖Z‖ ≤ (η/ℓ) a`,
  `η ‖∇^η Z‖ ≤ (η/ℓ)² a` on the staples (rs19's `a = max (ℓ h, ℓ² g)` for `Z = η A`), staple
  transports within `c (η/ℓ)²` of `1`, `a, c ∈ [0, 1]`: `ℓ³ ‖F‖ ≤ C_F (c + a) a`,
  `C_F = n_d (37 + 32 e⁴ / 3)`, `n_d = 2 (d - 1) ‖π‖` (the proof gives `n_d (37 + 32 e⁴ / 3)`
  from the sharper `(n_d / 2) (74 + 64 e⁴ / 3)`, `currentRemainder_constant_le`).
* `analyticAt_currentRemainder`: `F` is entire in `Z`, at a background in any `Γ`.
* **(J14)** `norm_currentRemainder_sub_le_scaled`: at amplitude `a₀`, difference at amplitude
  `b`, `2 a₀ + c ≤ 1`: `ℓ³ ‖F(Z₂) - F(Z₁)‖ ≤ 4 C_F (c + a₀) b`, by Cauchy's estimate `M / R`
  on circles about the segment (`Complex.norm_sub_le_of_forall_mem_sphere_norm_le`,
  `norm_currentRemainder_sub_le_div`).
* **(R4-38)** `norm_currentRemainder_smul_le_spacing` (rs19 §31.1): at a background `W` in a group
  `Γ` with `‖W^{±1} • 1‖ ≤ R`, `1 ≤ R`, staple transports and their inverses within `ε` of `1`,
  for the increment `η Y` with `‖Y‖ ≤ h`, `‖∇_W Y‖ ≤ g`:
  `‖F‖ ≤ n_d R²⁰ [10 ε η⁻² h + 7 h g + 20 ε η⁻¹ h² + (32/3) e^{4ηh} h³]`, the printed constant.
  It is the basic estimate at `Γ` (`norm_current_expField_mul_smul_sub_sub_le`, one
  `norm_staplePair_expField_mul_smul_sub_le` per plane) plus (J10) at `Γ`
  (`norm_sum_covPathSum_stapleWord_sub_curlAdjointCurl_smul_le`, `10 R⁸ ε r` per plane).
  **(R4-40)** `norm_currentRemainder_smul_le_scaled`: `ℓ³ ‖F‖ ≤ R²⁰ C_F (c + a) a`, with the
  constant `C_F` of (J13). **(R4-41)** `norm_currentRemainder_smul_sub_le_scaled`:
  `ℓ³ ‖F(Y₂) - F(Y₁)‖ ≤ 4 R²⁰ C_F (c + a₀) b`, Cauchy on circles about the segment as in (J14).
* **(R5-10)** `norm_currentRemainder_smul_sub_fderiv_le` (rs19 §34.2): for `a ≤ 1/4`, `c ≤ 1`,
  `ℓ³ ‖F(Y) - DF(0)[η Y]‖ ≤ 6 R²⁰ C_F a²`, the fixed-radius Cauchy step
  (`Complex.norm_sub_fderiv_apply_le_six_mul_of_norm_le_mul`) on the fields fixed by `π` on the
  read, with the read gauge `max (ℓ sup ‖Y‖, ℓ² sup ‖∇_W Y‖)`.
* **(R5-12)** at the base: `norm_current_smul_le_scaled`, `‖J₀(l)‖ ≤ n_d c / (η ℓ²)`, and
  `norm_curlAdjointCurl_smul_le`, `‖D⋆ T (η Y)(l)‖ ≤ 2 ν R² g / η`, `ν = 2 (d - 1)`.

**Norms.** All norms are the C*-norm of `A` (the operator norm for `A = M_N(ℂ)`), and `C_F` does
not depend on `N`. [CA] I:10303–10375 states (J13)–(J14) in the normalised Hilbert–Schmidt norm
`|X| = N^{-1/2} ‖X‖_HS`, with a constant `c_F(d, N)`. Since `|X| ≤ ‖X‖ ≤ N^{1/2} |X|`, the
operator-norm form gives [CA]'s with `c_F(d, N) = N C_F` (inputs of size `|·| ≤ a`,
`N^{1/2} a ≤ 1`); the converse loses powers of `N`. No consumer needs the [CA]-norm form yet.

The real-increment basic estimate `norm_current_twistField_sub_sub_le` (`BackgroundExpansion`) is
proved independently, with its own explicit constant. It is not derived from the complex
`norm_current_expField_mul_sub_sub_le` (through `current_toUnits`): that needs a comparison of the
two constants, which is not done.
-/

@[expose] public section

open NormedSpace ComplexStarModule
open Complex (I)

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### The covariant generators of a word -/

section Generators

variable [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **The covariant generators of a word** from `x`: the generator `covStepGen` of each step,
transported by `W` along the earlier steps, for a background in a group `Γ` acting on `A` by left
multiplication (unitary or units). Their sum is `covPathSum` (`sum_covPathGens`). -/
noncomputable def covPathGens {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
    (W : LatticeLink X ι → Γ) (h : LatticeLink X ι → A) : X → List (ι × Bool) → List A
  | _, [] => []
  | x, s :: w => covStepGen e W h x s ::
      (covPathGens W h (stepTarget e x s) w).map (ConjAct.smulOneHom A (stepTransport e W x s) • ·)

@[simp]
theorem covPathGens_nil {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
    (W : LatticeLink X ι → Γ) (h : LatticeLink X ι → A) (x : X) : covPathGens e W h x [] = [] :=
  rfl

theorem covPathGens_cons (h : LatticeLink X ι → A) (x : X) (s : ι × Bool) (w : List (ι × Bool)) :
    covPathGens e W h x (s :: w) = covStepGen e W h x s ::
      (covPathGens e W h (stepTarget e x s) w).map (unitaryConj (stepTransport e W x s)) := by
  rw [covPathGens]
  congr 2
  funext a
  exact smulOneHom_smul_eq_unitaryConj _ _

theorem sum_covPathGens {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
    (W : LatticeLink X ι → Γ) (h : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    (covPathGens e W h x w).sum = covPathSum e W h x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih => rw [covPathGens, List.sum_cons, ← List.smul_sum, ih, covPathSum_cons_smul]

/-- `exp (i z₁) ⋯ exp (i zₘ) exp (-i zₘ) ⋯ exp (-i z₁) = 1`. -/
theorem prod_exp_mul_prod_exp_reverse (G : List A) :
    ((G.map (I • ·)).map exp).prod * ((G.reverse.map ((-I) • ·)).map exp).prod = 1 := by
  induction G with
  | nil => simp
  | cons z G ih =>
    have h1 : exp (I • z) * exp ((-I) • z) = 1 := by
      let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
      rw [← exp_add_of_commute ((Commute.refl z).smul_left I |>.smul_right (-I)), ← add_smul,
        add_neg_cancel, zero_smul, exp_zero]
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_nil, List.prod_nil, mul_one]
    rw [mul_assoc, ← mul_assoc ((G.map (I • ·)).map exp).prod, ih, one_mul, h1]

end Generators

/-! ### The covariant generators at a background group -/

section GeneratorsGroup

variable [AddCommGroup X] (e : ι → X) {Γ : Type*} [Group Γ] [MulAction Γ A]
  [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ)

/-- **Moving `g • 1` through an exponential**: `(g • 1) exp z = exp (Ad_g z) (g • 1)`, `Ad_g`
Mathlib's conjugation action (`ConjAct.smulOneHom`). -/
theorem smul_one_mul_exp (g : Γ) (z : A) :
    g • (1 : A) * exp z = exp (ConjAct.smulOneHom A g • z) * g • (1 : A) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [ConjAct.smulOneHom_smul, ← ConjAct.ofConjAct_smulOneHom_inv g,
    ← ConjAct.ofConjAct_smulOneHom g, exp_units_conj, mul_assoc, Units.inv_mul, mul_one]

/-- **Moving `g • 1` through a product of exponentials**. -/
theorem smul_one_mul_prod_exp (g : Γ) (G : List A) :
    g • (1 : A) * (G.map exp).prod =
      ((G.map (ConjAct.smulOneHom A g • ·)).map exp).prod * g • (1 : A) := by
  induction G with
  | nil => simp
  | cons z G ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, smul_one_mul_exp, mul_assoc, ih]
    simp only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def, mul_assoc]

/-- One step of `exp (i Z) W` at a background in `Γ`: `exp (i g_s) (W_s • 1)`,
`g_s = covStepGen`. -/
theorem coe_stepTransport_expField_mul_smul (Z : LatticeLink X ι → A) (x : X) (s : ι × Bool) :
    ((stepTransport e (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x s :
        Aˣ) : A) =
      exp (I • covStepGen e W Z x s) * (stepTransport e W x s • (1 : A)) := by
  obtain ⟨μ, _ | _⟩ := s
  · simp only [stepTransport, Bool.false_eq_true, ↓reduceIte, Pi.mul_apply, Function.comp_apply,
      mul_inv_rev, Units.val_mul, coe_expField_inv, covStepGen, ← map_inv,
      MonoidHom.coe_toHomUnits, MonoidHom.smulOneHom_apply, smul_neg, smul_comm I]
    rw [smul_one_mul_exp, smul_neg]
  · simp [stepTransport, covStepGen, MonoidHom.smulOneHom_apply]

/-- **The transport of `exp (i Z) W` along a word**, at a background in `Γ`:
`exp (i g₁) ⋯ exp (i gₘ) (W_w • 1)`, `gₖ` the covariant generators (`covPathGens`). -/
theorem coe_pathHolonomy_expField_mul_smul (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    ((pathHolonomy e (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x w :
        Aˣ) : A) =
      (((covPathGens e W Z x w).map (I • ·)).map exp).prod * (pathHolonomy e W x w • (1 : A)) := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathHolonomy_cons, Units.val_mul, ih, coe_stepTransport_expField_mul_smul, covPathGens,
      pathHolonomy_cons, mul_smul, mul_assoc, ← mul_assoc (stepTransport e W x s • (1 : A)),
      smul_one_mul_prod_exp, mul_assoc, smul_one_mul]
    simp only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def, mul_assoc,
      smul_comm I]

/-- **The inverse transport of `exp (i Z) W`**, at a background in `Γ`:
`(W_w⁻¹ • 1) exp (-i gₘ) ⋯ exp (-i g₁)`. -/
theorem coe_pathHolonomy_expField_mul_smul_inv (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    (((pathHolonomy e (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x w)⁻¹ :
        Aˣ) : A) =
      (pathHolonomy e W x w)⁻¹ • (1 : A) *
        ((((covPathGens e W Z x w).reverse.map ((-I) • ·)).map exp).prod) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [coe_pathHolonomy_expField_mul_smul, mul_assoc,
    ← mul_assoc (pathHolonomy e W x w • (1 : A)), smul_one_mul, smul_smul, mul_inv_cancel,
    one_smul, one_mul, prod_exp_mul_prod_exp_reverse]

theorem covPathGens_smul (c : ℂ) (h : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    covPathGens e W (c • h) x w = (covPathGens e W h x w).map (c • ·) := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [covPathGens, covPathGens, ih, List.map_cons, List.map_map, List.map_map]
    congr 1
    · obtain ⟨μ, _ | _⟩ := s
      · simp only [covStepGen, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply, smul_comm _ c,
          smul_neg]
      · simp only [covStepGen, ↓reduceIte, Pi.smul_apply]
    · congr 1
      funext a
      simp only [Function.comp_apply, smul_comm _ c]

/-- **One step of `exp (i t Z) W` as `v exp (t z) u`**: `v u = W_s • 1`, `‖z‖ = ‖Z‖` on the link
of the step, `‖v‖ ‖u‖ ≤ R` if `‖W^{±1} • 1‖ ≤ R` there: `exp (i t Z) (W • 1)` forward,
`(W⁻¹ • 1) exp (-i t Z)` backward. -/
theorem exists_coe_stepTransport_expField_mul_smul (Z : LatticeLink X ι → A) (x : X)
    (s : ι × Bool) {R : ℝ}
    (hR : ‖W (stepLink e x s) • (1 : A)‖ ≤ R ∧ ‖(W (stepLink e x s))⁻¹ • (1 : A)‖ ≤ R) :
    ∃ v z u : A, v * u = stepTransport e W x s • (1 : A) ∧ ‖v‖ * ‖u‖ ≤ R ∧
      ‖z‖ = ‖Z (stepLink e x s)‖ ∧ ∀ t : ℝ,
        ((stepTransport e (expField ((t : ℂ) • Z) *
          ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x s : Aˣ) : A) =
          v * exp (t • z) * u := by
  have h1 : ‖(1 : A)‖ ≤ 1 := by
    nontriviality A
    rw [CStarRing.norm_one]
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR.1
  obtain ⟨μ, _ | _⟩ := s
  · refine ⟨(W ⟨x - e μ, μ⟩)⁻¹ • (1 : A), -(I • Z ⟨x - e μ, μ⟩), 1, by
      simp [stepTransport], ?_, by simp [stepLink, norm_smul], fun t ↦ ?_⟩
    · have := mul_le_mul hR.2 h1 (norm_nonneg _) hR0
      simpa [stepLink] using this
    · simp only [stepTransport, Bool.false_eq_true, ↓reduceIte, Pi.mul_apply,
        Function.comp_apply, mul_inv_rev, Units.val_mul, coe_expField_inv, ← map_inv,
        MonoidHom.coe_toHomUnits, MonoidHom.smulOneHom_apply, Pi.smul_apply, mul_one,
        smul_neg, smul_comm I, Complex.coe_smul]
  · refine ⟨1, I • Z ⟨x, μ⟩, W ⟨x, μ⟩ • (1 : A), by simp [stepTransport], ?_,
      by simp [stepLink, norm_smul], fun t ↦ ?_⟩
    · have := mul_le_mul h1 hR.1 (norm_nonneg _) zero_le_one
      simpa [stepLink] using this
    · simp only [stepTransport, ↓reduceIte, Pi.mul_apply, Function.comp_apply, Units.val_mul,
        coe_expField, MonoidHom.coe_toHomUnits, MonoidHom.smulOneHom_apply, Pi.smul_apply,
        one_mul, smul_comm I, Complex.coe_smul]

/-- **The transport of `exp (i t Z) W` along a word to second order, in the factors**: with
`σ = ∑ ‖Z‖` over the links of the word and `‖W^{±1} • 1‖ ≤ R` on them, there are `L, Q` with
`‖L‖ ≤ R^m σ`, `‖Q‖ ≤ R^m σ² / 2` and, for `t ≥ 0`,
`‖(exp (i t Z) W)_w - W_w • 1 - t L - t² Q‖ ≤ R^m (e^{tσ} - 1 - tσ - (tσ)² / 2)`, `m` the length
of the word (`List.norm_mul_exp_mul_mul_sub_taylor_le`, one step at a time). -/
theorem exists_norm_coe_pathHolonomy_expField_mul_smul_sub_le (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ l ∈ pathLinks e x w, ‖W l • (1 : A)‖ ≤ R ∧ ‖(W l)⁻¹ • (1 : A)‖ ≤ R) :
    ∃ L Q : A, ‖pathHolonomy e W x w • (1 : A)‖ ≤ R ^ w.length ∧
      ‖L‖ ≤ R ^ w.length * ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum ∧
      ‖Q‖ ≤ R ^ w.length * (((pathLinks e x w).map fun l ↦ ‖Z l‖).sum ^ 2 / 2) ∧
      ∀ t : ℝ, 0 ≤ t → ‖((pathHolonomy e (expField ((t : ℂ) • Z) *
          ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x w : Aˣ) : A) -
          pathHolonomy e W x w • (1 : A) - t • L - t ^ 2 • Q‖ ≤
        R ^ w.length * (Real.exp (t * ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum) - 1 -
          t * ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum -
          (t * ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum) ^ 2 / 2) := by
  induction w generalizing x with
  | nil =>
    refine ⟨0, 0, ?_, by simp, by simp, fun t _ ↦ by simp⟩
    simp only [pathHolonomy_nil, one_smul, List.length_nil, pow_zero]
    nontriviality A
    rw [CStarRing.norm_one]
  | cons s w ih =>
    obtain ⟨L', Q', hP', hL', hQ', hF'⟩ := ih (stepTarget e x s) fun l hl ↦ hR l (by simp [hl])
    obtain ⟨v, z, u, hvu, hc, hz, hfac⟩ :=
      exists_coe_stepTransport_expField_mul_smul e W Z x s (hR _ (by simp))
    set σ' := ((pathLinks e (stepTarget e x s) w).map fun l ↦ ‖Z l‖).sum with hσ'
    set P' := pathHolonomy e W (stepTarget e x s) w • (1 : A)
    have hσ : ((pathLinks e x (s :: w)).map fun l ↦ ‖Z l‖).sum = ‖z‖ + σ' := by
      simp [hz, σ']
    have hP : pathHolonomy e W x (s :: w) • (1 : A) = v * u * P' := by
      rw [pathHolonomy_cons, mul_smul, ← smul_one_mul (stepTransport e W x s), hvu]
    have hσ0 : 0 ≤ σ' := List.sum_nonneg (by simp)
    have hpow : R ^ (s :: w).length = R * R ^ w.length := by
      rw [List.length_cons, pow_succ']
    have step (t : ℝ) (ht : 0 ≤ t) := List.norm_mul_exp_mul_mul_sub_taylor_le (v := v)
      (z := t • z) (u := u) (L := t • L') (Q := t ^ 2 • Q') (s := t * σ') hc hP'
      (by rw [norm_smul, Real.norm_of_nonneg ht]; nlinarith [norm_nonneg L'])
      (by rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht 2)]
          have := mul_le_mul_of_nonneg_left hQ' (pow_nonneg ht 2)
          linarith [show t ^ 2 * (R ^ w.length * (σ' ^ 2 / 2)) =
            R ^ w.length * ((t * σ') ^ 2 / 2) by ring])
      (hF' t ht)
    have hzt (t : ℝ) (ht : 0 ≤ t) : ‖t • z‖ + t * σ' = t * (‖z‖ + σ') := by
      rw [norm_smul, Real.norm_of_nonneg ht]
      ring
    have e₁ (t : ℝ) : v * u * (t • L') + v * (t • z) * u * P' =
        t • (v * u * L' + v * z * u * P') := by
      simp only [smul_add, mul_smul_comm, smul_mul_assoc]
    have e₂ (t : ℝ) : v * u * (t ^ 2 • Q') + v * (t • z) * u * (t • L') +
        (2 : ℝ)⁻¹ • (v * ((t • z) * (t • z)) * u * P') =
        t ^ 2 • (v * u * Q' + v * z * u * L' + (2 : ℝ)⁻¹ • (v * (z * z) * u * P')) := by
      simp only [smul_add, mul_smul_comm, smul_mul_assoc, smul_smul]
      module
    refine ⟨v * u * L' + v * z * u * P',
      v * u * Q' + v * z * u * L' + (2 : ℝ)⁻¹ • (v * (z * z) * u * P'), ?_, ?_, ?_, fun t ht ↦ ?_⟩
    · rw [hP, hpow]
      refine (norm_mul_le _ _).trans ?_
      exact mul_le_mul ((norm_mul_le _ _).trans hc) hP' (norm_nonneg _) hR0
    · have h := (step 1 zero_le_one).1
      rw [e₁, one_smul, hzt 1 zero_le_one, one_mul] at h
      rw [hpow, hσ]
      exact h
    · have h := (step 1 zero_le_one).2.1
      rw [e₂, one_pow, one_smul, hzt 1 zero_le_one, one_mul] at h
      rw [hpow, hσ]
      exact h
    · have h := (step t ht).2.2
      rw [e₁, e₂, hzt t ht] at h
      rw [pathHolonomy_cons, Units.val_mul, hfac, hP, hpow, hσ]
      exact h

/-- **The transport of `exp (i Z) W` along a word to second order** (rs19 §31.1, the Taylor
remainder of the original word): with `gₖ` the covariant generators (`covPathGens`),
`‖(exp (i Z) W)_w - (1 + i ∑ gₖ - f''(0) / 2) (W_w • 1)‖ ≤ R^m (e^σ - 1 - σ - σ² / 2)`,
`f''(0) = expProdDeriv₂ g`, `σ = ∑ ‖Z‖` over the links of the word, `‖W^{±1} • 1‖ ≤ R` on them,
`m` its length. The remainder is that of the factors `exp (± i Z) W^{±1}` (of norms `‖Z‖`, `R`),
not of the generators (`List.norm_sub_mul_taylor_mul_le_of_forall_eq`). -/
theorem norm_coe_pathHolonomy_expField_mul_smul_sub_le (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ l ∈ pathLinks e x w, ‖W l • (1 : A)‖ ≤ R ∧ ‖(W l)⁻¹ • (1 : A)‖ ≤ R) :
    ‖((pathHolonomy e (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x w :
        Aˣ) : A) - (1 + I • (covPathGens e W Z x w).sum -
          (2 : ℝ)⁻¹ • List.expProdDeriv₂ (covPathGens e W Z x w)) *
        (pathHolonomy e W x w • (1 : A))‖ ≤
      R ^ w.length * (Real.exp ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum - 1 -
        ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum -
        ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum ^ 2 / 2) := by
  obtain ⟨L, Q, -, -, -, hF⟩ :=
    exists_norm_coe_pathHolonomy_expField_mul_smul_sub_le e W Z x w hR0 hR
  set G := covPathGens e W Z x w
  have hX (t : ℝ) (_ : 0 ≤ t) (_ : t ≤ 1) :
      ((pathHolonomy e (expField ((t : ℂ) • Z) *
        ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x w : Aˣ) : A) =
        1 * List.expProd (G.map (I • ·)) t * (pathHolonomy e W x w • (1 : A)) := by
    rw [one_mul, coe_pathHolonomy_expField_mul_smul, covPathGens_smul, List.expProd]
    simp only [List.map_map]
    congr 2
    refine List.map_congr_left fun g _ ↦ ?_
    simp only [Function.comp_apply]
    rw [smul_comm I (t : ℂ) g, Complex.coe_smul]
  have h := List.norm_sub_mul_taylor_mul_le_of_forall_eq (pow_nonneg hR0 _)
    (List.sum_nonneg (by simp)) hF hX
  have hs : (G.map (I • ·)).sum = I • G.sum := (List.smul_sum ..).symm
  have hD : List.expProdDeriv₂ (G.map (I • ·)) = -List.expProdDeriv₂ G := by
    rw [List.expProdDeriv₂_map_smul, Complex.I_mul_I, neg_one_smul]
  simp only [Complex.ofReal_one, one_smul, one_mul, hs, hD, smul_neg, ← sub_eq_add_neg] at h
  exact h

/-- **The inverse transport of `exp (i Z) W` to second order**:
`‖(exp (i Z) W)_w⁻¹ - (W_w⁻¹ • 1) (1 - i ∑ gₖ - f''_{rev}(0) / 2)‖ ≤ R^m (e^σ - 1 - σ - σ² / 2)`,
`f''_{rev}(0) = expProdDeriv₂` of the reversed generators: the reversed word
(`pathHolonomy_invRev`) in `norm_coe_pathHolonomy_expField_mul_smul_sub_le`'s first step. -/
theorem norm_coe_pathHolonomy_expField_mul_smul_inv_sub_le (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ l ∈ pathLinks e x w, ‖W l • (1 : A)‖ ≤ R ∧ ‖(W l)⁻¹ • (1 : A)‖ ≤ R) :
    ‖(((pathHolonomy e (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x w)⁻¹ :
        Aˣ) : A) - (pathHolonomy e W x w)⁻¹ • (1 : A) *
        (1 - I • (covPathGens e W Z x w).sum -
          (2 : ℝ)⁻¹ • List.expProdDeriv₂ (covPathGens e W Z x w).reverse)‖ ≤
      R ^ w.length * (Real.exp ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum - 1 -
        ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum -
        ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum ^ 2 / 2) := by
  have hl := pathLinks_invRev (e := e) x w
  obtain ⟨L, Q, -, -, -, hF⟩ :=
    exists_norm_coe_pathHolonomy_expField_mul_smul_sub_le e W Z (pathEnd e x w)
      (FreeGroup.invRev w) hR0 fun l hl' ↦ hR l (by rwa [hl, List.mem_reverse] at hl')
  rw [hl, List.map_reverse, List.sum_reverse, FreeGroup.invRev_length, pathHolonomy_invRev]
    at hF
  set G := covPathGens e W Z x w
  have hX (t : ℝ) (_ : 0 ≤ t) (_ : t ≤ 1) :
      ((pathHolonomy e (expField ((t : ℂ) • Z) *
        ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) (pathEnd e x w)
          (FreeGroup.invRev w) : Aˣ) : A) =
        (pathHolonomy e W x w)⁻¹ • (1 : A) * List.expProd (G.reverse.map ((-I) • ·)) t * 1 := by
    rw [mul_one, pathHolonomy_invRev, coe_pathHolonomy_expField_mul_smul_inv, covPathGens_smul,
      List.expProd]
    simp only [List.map_map, List.map_reverse]
    congr 3
    refine List.map_congr_left fun g _ ↦ ?_
    simp only [Function.comp_apply]
    rw [smul_comm (-I) (t : ℂ) g, Complex.coe_smul]
  have h := List.norm_sub_mul_taylor_mul_le_of_forall_eq (pow_nonneg hR0 _)
    (List.sum_nonneg (by simp)) hF hX
  have hs : (G.reverse.map ((-I) • ·)).sum = -(I • G.sum) := by
    rw [← List.smul_sum, List.sum_reverse, neg_smul]
  have hD : List.expProdDeriv₂ (G.reverse.map ((-I) • ·)) = -List.expProdDeriv₂ G.reverse := by
    rw [List.expProdDeriv₂_map_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
  simp only [Complex.ofReal_one, one_smul, mul_one, hs, hD, smul_neg, ← sub_eq_add_neg,
    pathHolonomy_invRev] at h
  exact h

end GeneratorsGroup

section GeneratorsUnitary

variable [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- One step of `exp (i Z) W`: `exp (i g_s) W_s`, `g_s = covStepGen`. -/
theorem coe_stepTransport_expField_mul (Z : LatticeLink X ι → A) (x : X) (s : ι × Bool) :
    ((stepTransport e (expField Z * (Unitary.toUnits ∘ W)) x s : Aˣ) : A) =
      exp (I • covStepGen e W Z x s) * ((stepTransport e W x s : unitary A) : A) := by
  rw [← MonoidHom.toHomUnits_smulOneHom_unitary, coe_stepTransport_expField_mul_smul,
    Submonoid.smul_def, smul_eq_mul, mul_one]

/-- **The transport of `exp (i Z) W` along a word** is `exp (i g₁) ⋯ exp (i gₘ) W_w`, `gₖ` the
covariant generators (`covPathGens`). -/
theorem coe_pathHolonomy_expField_mul (Z : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    ((pathHolonomy e (expField Z * (Unitary.toUnits ∘ W)) x w : Aˣ) : A) =
      (((covPathGens e W Z x w).map (I • ·)).map exp).prod *
        ((pathHolonomy e W x w : unitary A) : A) := by
  rw [← MonoidHom.toHomUnits_smulOneHom_unitary, coe_pathHolonomy_expField_mul_smul,
    Submonoid.smul_def, smul_eq_mul, mul_one]

/-- **The inverse transport of `exp (i Z) W`**: `W_w⁻¹ exp (-i gₘ) ⋯ exp (-i g₁)`. -/
theorem coe_pathHolonomy_expField_mul_inv (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    (((pathHolonomy e (expField Z * (Unitary.toUnits ∘ W)) x w)⁻¹ : Aˣ) : A) =
      (((pathHolonomy e W x w)⁻¹ : unitary A) : A) *
        ((((covPathGens e W Z x w).reverse.map ((-I) • ·)).map exp).prod) := by
  rw [← MonoidHom.toHomUnits_smulOneHom_unitary, coe_pathHolonomy_expField_mul_smul_inv,
    Submonoid.smul_def, smul_eq_mul, mul_one]

end GeneratorsUnitary

/-! ### The holomorphic imaginary part of a pair of staples -/

section Algebra

/-- `σ³ e^σ / 6` is monotone on `[0, ∞)`. -/
theorem pow_mul_exp_le_of_le {σ s : ℝ} (n : ℕ) (h0 : 0 ≤ σ) (h : σ ≤ s) :
    σ ^ n * Real.exp σ ≤ s ^ n * Real.exp s :=
  mul_le_mul (pow_le_pow_left₀ h0 h n) (Real.exp_le_exp.2 h) (Real.exp_pos _).le
    (pow_nonneg (h0.trans h) n)

/-- The holomorphic imaginary part `(2i)⁻¹ ((E S - S⁻¹ E⁻¹) - (S - S⁻¹)) - ∑ H` of a staple
twisted by the complex generators `H`, `E = exp (i h₁) ⋯ exp (i hₘ)`, for a transport `S` in a group
acting on `A` by left multiplication (the unitary group, the units `Aˣ`), read as `S • 1`. -/
noncomputable def stapleImRemainder {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
    (H : List A) (S : Γ) : A :=
  (2 * I)⁻¹ • ((((H.map (I • ·)).map exp).prod * (S • (1 : A)) -
    (S⁻¹ • (1 : A)) * ((H.reverse.map ((-I) • ·)).map exp).prod) -
    (S • (1 : A) - S⁻¹ • (1 : A))) - H.sum

/-- At a unitary transport `S • 1 = S`. -/
theorem stapleImRemainder_unitary (H : List A) (S : unitary A) :
    stapleImRemainder H S = (2 * I)⁻¹ • ((((H.map (I • ·)).map exp).prod * S -
      ((S⁻¹ : unitary A) : A) * ((H.reverse.map ((-I) • ·)).map exp).prod) -
      ((S : A) - ((S⁻¹ : unitary A) : A))) - H.sum := by
  simp only [stapleImRemainder, Submonoid.smul_def, smul_eq_mul, mul_one]

/-- **The remainder of a twisted transport, complex generators**: for `E = exp (i x₁) ⋯ exp (i xₘ)`
with `∑ ‖xᵢ‖ ≤ s` and a transport `S` with `S^{±1}` within `ε` of `1`,
`stapleImRemainder H S = -(2i)⁻¹ (f''(0) - (∑ xᵢ)²) + X`,
`‖X‖ ≤ s³ e^s / 6 + (s + s² e^s / 2) ε`. -/
theorem exists_stapleImRemainder_eq {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
    (H : List A) (S : Γ) {s ε : ℝ} (hs : (H.map (‖·‖)).sum ≤ s)
    (hS : ‖S • (1 : A) - 1‖ ≤ ε) (hS' : ‖S⁻¹ • (1 : A) - 1‖ ≤ ε) :
    ∃ X : A, stapleImRemainder H S =
        -((2 * I)⁻¹ • (List.expProdDeriv₂ H - H.sum * H.sum)) + X ∧
      ‖X‖ ≤ s ^ 3 / 6 * Real.exp s + (s + s ^ 2 / 2 * Real.exp s) * ε := by
  obtain ⟨X, hX, hXn⟩ := List.exists_two_I_inv_smul_prod_exp_mul_sub H hS hS'
  refine ⟨X, hX, hXn.trans ?_⟩
  set σ := (H.map (‖·‖)).sum
  have h0 : 0 ≤ σ := List.sum_nonneg (by simp)
  have hε : 0 ≤ ε := (norm_nonneg _).trans hS
  have t₃ := Real.exp_sub_one_sub_sub_le_mul_exp h0
  have t₂ := Real.exp_sub_one_sub_le_mul_exp h0
  have m₃ := pow_mul_exp_le_of_le 3 h0 hs
  have m₂ := pow_mul_exp_le_of_le 2 h0 hs
  have k : (σ + (Real.exp σ - 1 - σ)) * ε ≤ (s + s ^ 2 / 2 * Real.exp s) * ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε
  linarith

/-- **The remainder of a twisted transport, complex generators**, at a unitary `S` within `ε` of
`1` (`exists_stapleImRemainder_eq`; `S⁻¹ = S⋆` is then within `ε` of `1` as well):
`(2i)⁻¹ ((E S - S⁻¹ E⁻¹) - (S - S⁻¹)) - ∑ xᵢ = -(2i)⁻¹ (f''(0) - (∑ xᵢ)²) + X`,
`‖X‖ ≤ s³ e^s / 6 + (s + s² e^s / 2) ε`. -/
theorem exists_two_I_inv_smul_prod_exp_mul_unitary_sub (H : List A) (S : unitary A) {s ε : ℝ}
    (hs : (H.map (‖·‖)).sum ≤ s) (hS : ‖(S : A) - 1‖ ≤ ε) :
    ∃ X : A, (2 * I)⁻¹ • ((((H.map (I • ·)).map exp).prod * S -
        ((S⁻¹ : unitary A) : A) * ((H.reverse.map ((-I) • ·)).map exp).prod) -
        ((S : A) - ((S⁻¹ : unitary A) : A))) - H.sum =
      -((2 * I)⁻¹ • (List.expProdDeriv₂ H - H.sum * H.sum)) + X ∧
      ‖X‖ ≤ s ^ 3 / 6 * Real.exp s + (s + s ^ 2 / 2 * Real.exp s) * ε := by
  have hS' : ‖((S⁻¹ : unitary A) : A) - 1‖ ≤ ε := by
    rwa [CStarRing.norm_coe_unitary_inv_sub_one]
  rw [← stapleImRemainder_unitary]
  exact exists_stapleImRemainder_eq H S hs (by simpa [Submonoid.smul_def] using hS)
    (by simpa [Submonoid.smul_def] using hS')

/-- **The remainder of a twisted transport from the expansion of the word** (rs19 §31.1): if
`E (S • 1)` and `(S⁻¹ • 1) E⁻¹` are within `τ` of `(1 + i ∑ hᵢ - f''(0) / 2) (S • 1)` and
`(S⁻¹ • 1) (1 - i ∑ hᵢ - f''_{rev}(0) / 2)`, `E = exp (i h₁) ⋯ exp (i hₘ)`, and `S^{±1} • 1` is
within `ε` of `1`, then `stapleImRemainder H S = -(2i)⁻¹ (f''(0) - (∑ hᵢ)²) + X` with
`‖X‖ ≤ τ + ε σ + ε σ² / 2`, `σ = ∑ ‖hᵢ‖`: the base factor costs `ε σ` at first and `ε σ² / 2` at
second order (rs19's "restoring the base factor"). -/
theorem exists_stapleImRemainder_eq_of_taylor {Γ : Type*} [Group Γ] [MulAction Γ A]
    [IsScalarTower Γ A A] (H : List A) (S : Γ) {ε τ : ℝ}
    (hS : ‖S • (1 : A) - 1‖ ≤ ε) (hSi : ‖S⁻¹ • (1 : A) - 1‖ ≤ ε)
    (hT : ‖((H.map (I • ·)).map exp).prod * S • (1 : A) -
      (1 + I • H.sum - (2 : ℝ)⁻¹ • List.expProdDeriv₂ H) * S • (1 : A)‖ ≤ τ)
    (hT' : ‖S⁻¹ • (1 : A) * ((H.reverse.map ((-I) • ·)).map exp).prod -
      S⁻¹ • (1 : A) * (1 - I • H.sum - (2 : ℝ)⁻¹ • List.expProdDeriv₂ H.reverse)‖ ≤ τ) :
    ∃ X : A, stapleImRemainder H S =
        -((2 * I)⁻¹ • (List.expProdDeriv₂ H - H.sum * H.sum)) + X ∧
      ‖X‖ ≤ τ + ε * (H.map (‖·‖)).sum + ε * ((H.map (‖·‖)).sum ^ 2 / 2) := by
  unfold stapleImRemainder
  have hσs : ‖H.sum‖ ≤ (H.map (‖·‖)).sum := List.norm_sum_le_sum_map_norm H
  have hD₀ := List.norm_expProdDeriv₂_le H
  have hD₀' := List.norm_expProdDeriv₂_le H.reverse
  rw [List.map_reverse, List.sum_reverse] at hD₀'
  have hD' := List.expProdDeriv₂_add_expProdDeriv₂_reverse H
  set s := H.sum
  set σ := (H.map (‖·‖)).sum
  set D := List.expProdDeriv₂ H
  set D' := List.expProdDeriv₂ H.reverse
  set E := ((H.map (I • ·)).map exp).prod
  set E' := ((H.reverse.map ((-I) • ·)).map exp).prod
  set Sp := S • (1 : A)
  set Sm := S⁻¹ • (1 : A)
  set R₁ := E * Sp - (1 + I • s - (2 : ℝ)⁻¹ • D) * Sp with hR₁
  set R₂ := Sm * E' - Sm * (1 - I • s - (2 : ℝ)⁻¹ • D') with hR₂
  have hD'' : D' = s * s + s * s - D := by rw [← hD']; abel
  have h2 (x : A) : (2 : ℝ)⁻¹ • x = (2 : ℂ)⁻¹ • x := by
    rw [← Complex.coe_smul]
    norm_num
  refine ⟨(2 * I)⁻¹ • (R₁ - R₂) + (2 : ℂ)⁻¹ • (s * (Sp - 1) + (Sm - 1) * s) -
    ((2 * I)⁻¹ * (2 : ℂ)⁻¹) • (D * (Sp - 1) - (Sm - 1) * D'), ?_, ?_⟩
  · have hY : (E * Sp - Sm * E') - (Sp - Sm) =
        R₁ - R₂ + I • (s * Sp + Sm * s) - (2 : ℂ)⁻¹ • (D * Sp - Sm * D') := by
      rw [hR₁, hR₂, h2, h2]
      clear_value Sp Sm
      simp only [add_mul, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    have h2I : (2 * I)⁻¹ * I = (2 : ℂ)⁻¹ := by field_simp
    rw [hY, smul_sub, smul_add, smul_smul, h2I, smul_smul, hD'']
    clear_value Sp Sm R₁ R₂
    simp only [mul_sub, sub_mul, mul_add, mul_one, one_mul, smul_sub, smul_add]
    module
  · have hσ0 : 0 ≤ σ := (norm_nonneg _).trans hσs
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans hS
    have n₁ : ‖(2 * I)⁻¹ • (R₁ - R₂)‖ ≤ 2⁻¹ * (τ + τ) := by
      rw [norm_smul]
      have : ‖(2 * I : ℂ)⁻¹‖ = 2⁻¹ := by simp
      rw [this]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add hT hT')
    have n₂ : ‖(2 : ℂ)⁻¹ • (s * (Sp - 1) + (Sm - 1) * s)‖ ≤ 2⁻¹ * (σ * ε + ε * σ) := by
      rw [norm_smul]
      have : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by simp
      rw [this]
      gcongr
      refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
        ((norm_mul_le _ _).trans ?_))
      · exact mul_le_mul hσs hS (norm_nonneg _) hσ0
      · exact mul_le_mul hSi hσs (norm_nonneg _) hε0
    have n₃ : ‖((2 * I)⁻¹ * (2 : ℂ)⁻¹) • (D * (Sp - 1) - (Sm - 1) * D')‖ ≤
        4⁻¹ * (σ ^ 2 * ε + ε * σ ^ 2) := by
      rw [norm_smul]
      have : ‖(2 * I)⁻¹ * (2 : ℂ)⁻¹‖ = 4⁻¹ := by simp; norm_num
      rw [this]
      gcongr
      refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
        ((norm_mul_le _ _).trans ?_))
      · exact mul_le_mul hD₀ hS (norm_nonneg _) (sq_nonneg _)
      · exact mul_le_mul hSi hD₀' (norm_nonneg _) hε0
    have := norm_sub_le ((2 * I)⁻¹ • (R₁ - R₂) + (2 : ℂ)⁻¹ • (s * (Sp - 1) + (Sm - 1) * s))
      (((2 * I)⁻¹ * (2 : ℂ)⁻¹) • (D * (Sp - 1) - (Sm - 1) * D'))
    have := norm_add_le ((2 * I)⁻¹ • (R₁ - R₂)) ((2 : ℂ)⁻¹ • (s * (Sp - 1) + (Sm - 1) * s))
    linarith

/-- **The basic estimate for a pair of staples, complex generators, at complex transports**
(rs19 §15.6 Steps 2–4 and §31 (R4-38), CMP 99 (1985), 75, (1.44)–(1.53)): for transports
`S, S′` in a group acting by left multiplication with `‖S^{±1}‖, ‖S′^{±1}‖ ≤ R`, `1 ≤ R`, and
`S^{±1}, S′^{±1}` within `ε` of `1`, for `H = (a, c + p₁, -Ad_S (a + p₂), -Ad_S c)` and
`H′ = (a, -Ad_{S′} (c′ + p₃), -Ad_{S′} (a - p₄), Ad_{S′} c′)` with entries in `A`, the two
remainders `stapleImRemainder` add up to at most `s³ e^s / 3 + (2 s + s² e^s) ε + 2 r γ +
14 r δ + 6 δ²`, `s = 4 R² r`, `δ = γ + 2 R ε r`: a conjugation costs `R²`
(`ConjAct.norm_smulOneHom_smul_le`) and moves by at most `2 R ε r`
(`ConjAct.norm_smulOneHom_smul_sub_le`); the commutators `[a, c]` of the two staples cancel to
`[a, c - c′]` (the opposite-side cancellation). The unitary case is `R = 1`
(`norm_stapleImRemainder_add_le`). -/
theorem norm_stapleImRemainder_add_le_of_norm_smul_one_le {Γ : Type*} [Group Γ] [MulAction Γ A]
    [IsScalarTower Γ A A] {a c c' p₁ p₂ p₃ p₄ : A} (S S' : Γ) {r γ ε R : ℝ} (hR : 1 ≤ R)
    (hra : ‖a‖ ≤ r) (hrc : ‖c‖ ≤ r) (hrc' : ‖c'‖ ≤ r) (hr₁ : ‖c + p₁‖ ≤ r) (hr₂ : ‖a + p₂‖ ≤ r)
    (hr₃ : ‖c' + p₃‖ ≤ r) (hr₄ : ‖a - p₄‖ ≤ r) (hγ₁ : ‖p₁‖ ≤ γ) (hγ₂ : ‖p₂‖ ≤ γ)
    (hγ₃ : ‖p₃‖ ≤ γ) (hγ₄ : ‖p₄‖ ≤ γ) (hγ : ‖c - c'‖ ≤ γ)
    (hSR : ‖S • (1 : A)‖ ≤ R) (hSR' : ‖S⁻¹ • (1 : A)‖ ≤ R)
    (hS'R : ‖S' • (1 : A)‖ ≤ R) (hS'R' : ‖S'⁻¹ • (1 : A)‖ ≤ R)
    (hS : ‖S • (1 : A) - 1‖ ≤ ε) (hSi : ‖S⁻¹ • (1 : A) - 1‖ ≤ ε)
    (hS' : ‖S' • (1 : A) - 1‖ ≤ ε) (hS'i : ‖S'⁻¹ • (1 : A) - 1‖ ≤ ε)
    {Ht Hf : List A} (hHt : Ht = [a, c + p₁, -(ConjAct.smulOneHom A S • (a + p₂)),
      -(ConjAct.smulOneHom A S • c)])
    (hHf : Hf = [a, -(ConjAct.smulOneHom A S' • (c' + p₃)),
      -(ConjAct.smulOneHom A S' • (a - p₄)), ConjAct.smulOneHom A S' • c']) :
    ‖stapleImRemainder Ht S + stapleImRemainder Hf S'‖ ≤
      (4 * R ^ 2 * r) ^ 3 / 3 * Real.exp (4 * R ^ 2 * r) +
        (2 * (4 * R ^ 2 * r) + (4 * R ^ 2 * r) ^ 2 * Real.exp (4 * R ^ 2 * r)) * ε +
        2 * r * γ + 14 * r * (γ + 2 * R * ε * r) + 6 * (γ + 2 * R * ε * r) ^ 2 := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hra
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans hγ
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hS
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hrR : r ≤ R ^ 2 * r := le_mul_of_one_le_left hr0 (one_le_pow₀ hR)
  have had {T : Γ} (h₁ : ‖T • (1 : A)‖ ≤ R) (h₂ : ‖T⁻¹ • (1 : A)‖ ≤ R) {z : A}
      (hz : ‖z‖ ≤ r) : ‖ConjAct.smulOneHom A T • z‖ ≤ R ^ 2 * r := by
    refine (ConjAct.norm_smulOneHom_smul_le T z).trans ?_
    have := mul_le_mul (mul_le_mul h₁ hz (norm_nonneg _) hR0) h₂ (norm_nonneg _)
      (mul_nonneg hR0 hr0)
    nlinarith
  have hσt : (Ht.map (‖·‖)).sum ≤ 4 * R ^ 2 * r := by
    simp only [hHt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_neg]
    linarith [had hSR hSR' hr₂, had hSR hSR' hrc]
  have hσf : (Hf.map (‖·‖)).sum ≤ 4 * R ^ 2 * r := by
    simp only [hHf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_neg]
    linarith [had hS'R hS'R' hr₃, had hS'R hS'R' hr₄, had hS'R hS'R' hrc']
  obtain ⟨Xt, hXt_eq, hXt⟩ := exists_stapleImRemainder_eq Ht S hσt hS hSi
  obtain ⟨Xf, hXf_eq, hXf⟩ := exists_stapleImRemainder_eq Hf S' hσf hS' hS'i
  rw [hXt_eq, hXf_eq]
  set δ := γ + 2 * R * ε * r with hδdef
  have hεr : 0 ≤ R * ε * r := mul_nonneg (mul_nonneg hR0 hε0) hr0
  have hγδ : γ ≤ δ := by rw [hδdef]; linarith
  have hconj {T : Γ} (h₂ : ‖T⁻¹ • (1 : A)‖ ≤ R) (h₃ : ‖T • (1 : A) - 1‖ ≤ ε)
      (h₄ : ‖T⁻¹ • (1 : A) - 1‖ ≤ ε) {z : A} (hz : ‖z‖ ≤ r) :
      ‖ConjAct.smulOneHom A T • z - z‖ ≤ 2 * R * ε * r := by
    refine (ConjAct.norm_smulOneHom_smul_sub_le T z).trans ?_
    have k₁ := mul_le_mul (mul_le_mul h₃ hz (norm_nonneg _) hε0) h₂ (norm_nonneg _)
      (mul_nonneg hε0 hr0)
    have k₂ := mul_le_mul hz h₄ (norm_nonneg _) hr0
    nlinarith [mul_nonneg (sub_nonneg.2 hR) (mul_nonneg hr0 hε0)]
  have hd {T : Γ} (h₂ : ‖T⁻¹ • (1 : A)‖ ≤ R) (h₃ : ‖T • (1 : A) - 1‖ ≤ ε)
      (h₄ : ‖T⁻¹ • (1 : A) - 1‖ ≤ ε) {z p : A} (hz : ‖z‖ ≤ r) (hp : ‖p‖ ≤ γ) :
      ‖-(ConjAct.smulOneHom A T • z - z) - p‖ ≤ δ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    linarith [hconj h₂ h₃ h₄ hz]
  have hd' {T : Γ} (h₂ : ‖T⁻¹ • (1 : A)‖ ≤ R) (h₃ : ‖T • (1 : A) - 1‖ ≤ ε)
      (h₄ : ‖T⁻¹ • (1 : A) - 1‖ ≤ ε) {z : A} (hz : ‖z‖ ≤ r) :
      ‖ConjAct.smulOneHom A T • z - z‖ ≤ δ :=
    (hconj h₂ h₃ h₄ hz).trans (by rw [hδdef]; linarith)
  set Ad := fun z : A ↦ ConjAct.smulOneHom A S • z with hAd
  set Ad' := fun z : A ↦ ConjAct.smulOneHom A S' • z with hAd'
  have hHt' : Ht = [a, c + p₁, -a + (-(Ad (a + p₂) - (a + p₂)) - p₂), -c + -(Ad c - c)] := by
    rw [hHt]
    simp only [List.cons.injEq, and_true, true_and]
    constructor <;> abel
  have hHf' : Hf = [a, -c' + (-(Ad' (c' + p₃) - (c' + p₃)) - p₃),
      -a + (-(Ad' (a - p₄) - (a - p₄)) - -p₄), -(-c') + (Ad' c' - c')] := by
    rw [hHf]
    simp only [List.cons.injEq, and_true, true_and]
    refine ⟨by abel, by abel, by abel⟩
  have hCt := expProdDeriv₂_sub_sum_mul_sum_staple a c p₁
    (-(Ad (a + p₂) - (a + p₂)) - p₂) (-(Ad c - c))
  have hCf := expProdDeriv₂_sub_sum_mul_sum_staple a (-c')
    (-(Ad' (c' + p₃) - (c' + p₃)) - p₃) (-(Ad' (a - p₄) - (a - p₄)) - -p₄) (Ad' c' - c')
  rw [← hHt'] at hCt
  rw [← hHf'] at hCf
  have hEt := norm_stapleCommutator_le (d₂ := p₁) (d₄ := -(Ad c - c)) hra hrc
    (hγ₁.trans hγδ) (hd hSR' hS hSi hr₂ hγ₂) (by rw [norm_neg]; exact hd' hSR' hS hSi hrc)
  have hEf := norm_stapleCommutator_le (c := -c') (d₄ := Ad' c' - c') hra
    (by rwa [norm_neg]) (hd hS'R' hS' hS'i hr₃ hγ₃)
    (hd (p := -p₄) hS'R' hS' hS'i hr₄ (by rwa [norm_neg])) (hd' hS'R' hS' hS'i hrc')
  set Ct := List.expProdDeriv₂ Ht - Ht.sum * Ht.sum
  set Cf := List.expProdDeriv₂ Hf - Hf.sum * Hf.sum
  obtain ⟨Et, hCt₁, hEt₁⟩ : ∃ E : A, Ct = 2 • (a * c - c * a) + E ∧
      ‖E‖ ≤ 14 * r * δ + 6 * δ ^ 2 := ⟨_, hCt, hEt⟩
  obtain ⟨Ef, hCf₁, hEf₁⟩ : ∃ E : A, Cf = 2 • (a * -c' - -c' * a) + E ∧
      ‖E‖ ≤ 14 * r * δ + 6 * δ ^ 2 := ⟨_, hCf, hEf⟩
  have hC : ‖Ct + Cf‖ ≤ 4 * r * γ + 2 * (14 * r * δ + 6 * δ ^ 2) := by
    have e : Ct + Cf = 2 • (a * (c - c') - (c - c') * a) + (Et + Ef) := by
      rw [hCt₁, hCf₁]
      simp only [mul_sub, sub_mul, mul_neg, neg_mul, smul_sub, sub_neg_eq_add]
      abel
    rw [e]
    have hac := norm_mul_sub_mul_le a (c - c')
    have hac' : ‖a‖ * ‖c - c'‖ ≤ r * γ := mul_le_mul hra hγ (norm_nonneg _) hr0
    have h2 : ‖2 • (a * (c - c') - (c - c') * a)‖ ≤ 2 * ‖a * (c - c') - (c - c') * a‖ := by
      rw [two_nsmul, two_mul]
      exact norm_add_le _ _
    linarith [norm_add_le (2 • (a * (c - c') - (c - c') * a)) (Et + Ef), norm_add_le Et Ef]
  have e : -((2 * I)⁻¹ • Ct) + Xt + (-((2 * I)⁻¹ • Cf) + Xf) =
      -((2 * I)⁻¹ • (Ct + Cf)) + (Xt + Xf) := by
    rw [smul_add]
    abel
  rw [e]
  have hI : ‖(2 * I)⁻¹ • (Ct + Cf)‖ = 2⁻¹ * ‖Ct + Cf‖ := by
    rw [norm_smul]
    simp
  have := norm_add_le (-((2 * I)⁻¹ • (Ct + Cf))) (Xt + Xf)
  rw [norm_neg, hI] at this
  have hX := norm_add_le Xt Xf
  linarith

/-- **The basic estimate for a pair of staples, complex generators** (rs19 §15.6 Steps 2–4,
CMP 99 (1985), 75, (1.44)–(1.53)): for `H = (a, c + p₁, -S (a + p₂) S⋆, -S c S⋆)` and
`H′ = (a, -S′ (c′ + p₃) S′⋆, -S′ (a - p₄) S′⋆, S′ c′ S′⋆)` with entries in `A` (no
self-adjointness), the two remainders `stapleImRemainder` add up to at most
`(64/3) r³ e^{4r} + (8 r + 16 r² e^{4r}) ε + 2 r γ + 14 r δ + 6 δ²`, `δ = γ + 2 ε r`: the case
`R = 1` of `norm_stapleImRemainder_add_le_of_norm_smul_one_le`. -/
theorem norm_stapleImRemainder_add_le {a c c' p₁ p₂ p₃ p₄ : A} (S S' : unitary A) {r γ ε : ℝ}
    (hra : ‖a‖ ≤ r) (hrc : ‖c‖ ≤ r) (hrc' : ‖c'‖ ≤ r) (hr₁ : ‖c + p₁‖ ≤ r) (hr₂ : ‖a + p₂‖ ≤ r)
    (hr₃ : ‖c' + p₃‖ ≤ r) (hr₄ : ‖a - p₄‖ ≤ r) (hγ₁ : ‖p₁‖ ≤ γ) (hγ₂ : ‖p₂‖ ≤ γ)
    (hγ₃ : ‖p₃‖ ≤ γ) (hγ₄ : ‖p₄‖ ≤ γ) (hγ : ‖c - c'‖ ≤ γ) (hS : ‖(S : A) - 1‖ ≤ ε)
    (hS' : ‖(S' : A) - 1‖ ≤ ε)
    {Ht Hf : List A} (hHt : Ht = [a, c + p₁, -unitaryConj S (a + p₂), -unitaryConj S c])
    (hHf : Hf = [a, -unitaryConj S' (c' + p₃), -unitaryConj S' (a - p₄), unitaryConj S' c']) :
    ‖stapleImRemainder Ht S + stapleImRemainder Hf S'‖ ≤
      64 / 3 * r ^ 3 * Real.exp (4 * r) + (8 * r + 16 * r ^ 2 * Real.exp (4 * r)) * ε +
        2 * r * γ + 14 * r * (γ + 2 * ε * r) + 6 * (γ + 2 * ε * r) ^ 2 := by
  have h₁ (u : unitary A) : ‖u • (1 : A)‖ ≤ 1 := by
    rw [Submonoid.smul_def, smul_eq_mul, mul_one]
    nontriviality A
    rw [CStarRing.norm_coe_unitary]
  have h₂ (u : unitary A) {δ : ℝ} (hu : ‖(u : A) - 1‖ ≤ δ) : ‖u • (1 : A) - 1‖ ≤ δ := by
    rwa [Submonoid.smul_def, smul_eq_mul, mul_one]
  have h₃ (u : unitary A) {δ : ℝ} (hu : ‖(u : A) - 1‖ ≤ δ) : ‖u⁻¹ • (1 : A) - 1‖ ≤ δ := by
    rwa [Submonoid.smul_def, smul_eq_mul, mul_one, CStarRing.norm_coe_unitary_inv_sub_one]
  refine (norm_stapleImRemainder_add_le_of_norm_smul_one_le S S' le_rfl hra hrc hrc' hr₁ hr₂
    hr₃ hr₄ hγ₁ hγ₂ hγ₃ hγ₄ hγ (h₁ S) (h₁ S⁻¹) (h₁ S') (h₁ S'⁻¹) (h₂ S hS) (h₃ S hS)
    (h₂ S' hS') (h₃ S' hS') (by simp only [hHt, smulOneHom_smul_eq_unitaryConj])
    (by simp only [hHf, smulOneHom_smul_eq_unitaryConj])).trans (le_of_eq ?_)
  simp only [one_pow, mul_one]
  ring

end Algebra

/-! ### The staples of a link at a unitary background, complex increments -/

section Staple

variable [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

theorem unitaryConj_one_apply (z : A) : unitaryConj (1 : unitary A) z = z := by
  simp [unitaryConj_apply]

/-- The staples of a link along its own direction have zero linearised transport. -/
theorem covPathSum_stapleWord_self (h : LatticeLink X ι → A) (x : X) (μ : ι) (b : Bool) :
    covPathSum e W h x (stapleWord μ μ b) = 0 := by
  cases b
  · have h₁ := covPathSum_stapleWord_false_add e W h x μ μ
    rw [pathHolonomy_stapleWord_self, unitaryConj_one_apply, sub_self,
      covariantSquareCurl_self, map_zero, add_zero] at h₁
    exact h₁
  · have h₁ := covPathSum_stapleWord_true_sub e W h x μ μ
    rw [pathHolonomy_stapleWord_self, unitaryConj_one_apply, sub_self,
      covariantSquareCurl_self, sub_zero] at h₁
    exact h₁

/-- **The holomorphic imaginary part of a transport of `exp (i Z) W`** minus that of `W` and the
linearised transport is the remainder `stapleImRemainder` of the covariant generators, at a
background in `Γ`. -/
theorem unitsImPart_pathHolonomy_expField_mul_sub_smul {Γ : Type*} [Group Γ] [MulAction Γ A]
    [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ) (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    unitsImPart (pathHolonomy e (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W))
        x w) - unitsImPart (A := A) (pathHolonomy e W x w) - covPathSum e W Z x w =
      stapleImRemainder (covPathGens e W Z x w) (pathHolonomy e W x w) := by
  rw [unitsImPart_units, unitsImPart, coe_pathHolonomy_expField_mul_smul,
    coe_pathHolonomy_expField_mul_smul_inv, ← sum_covPathGens, stapleImRemainder,
    smul_sub (2 * I)⁻¹ (_ - _)]

/-- **The holomorphic imaginary part of a transport of `exp (i Z) W`** minus that of `W` and the
linearised transport is the remainder `stapleImRemainder` of the covariant generators. -/
theorem unitsImPart_pathHolonomy_expField_mul_sub (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    unitsImPart (pathHolonomy e (expField Z * (Unitary.toUnits ∘ W)) x w) -
        (ℑ ((pathHolonomy e W x w : unitary A) : A) : A) - covPathSum e W Z x w =
      stapleImRemainder (covPathGens e W Z x w) (pathHolonomy e W x w) := by
  rw [← unitsImPart_unitary, ← MonoidHom.toHomUnits_smulOneHom_unitary]
  exact unitsImPart_pathHolonomy_expField_mul_sub_smul e W Z x w

/-- **The covariant generators of the staple along `+ν`**, in the covariant differences. -/
theorem covPathGens_stapleWord_true {ξ : ℝ} (hξ : ξ ≠ 0) (h : LatticeLink X ι → A) (x : X)
    (μ ν : ι) :
    covPathGens e W h x (stapleWord μ ν true) =
      [h ⟨x, μ⟩, h ⟨x, ν⟩ + ξ • covariantGrad e ξ W h μ ⟨x, ν⟩,
        -unitaryConj (pathHolonomy e W x (stapleWord μ ν true))
          (h ⟨x, μ⟩ + ξ • covariantGrad e ξ W h ν ⟨x, μ⟩),
        -unitaryConj (pathHolonomy e W x (stapleWord μ ν true)) (h ⟨x, ν⟩)] := by
  have s₁ : x + e μ + e ν - e μ = x + e ν := by abel
  have s₂ : x + e ν - e ν = x := by abel
  rw [smul_covariantGrad e hξ, smul_covariantGrad e hξ]
  simp only [covPathGens_cons, covPathGens_nil, pathHolonomy, stapleWord, stepTarget, ↓reduceIte,
    Bool.false_eq_true, Bool.not_true, List.map_cons, List.map_nil, covStepGen_unitary,
    stepTransport, map_neg, s₁, s₂, add_sub_cancel, mul_one]
  simp only [← unitaryConj_mul_apply, List.cons.injEq, and_true, true_and]
  congr 3
  group

/-- **The covariant generators of the staple along `-ν`**, in the covariant differences. -/
theorem covPathGens_stapleWord_false {ξ : ℝ} (hξ : ξ ≠ 0) (h : LatticeLink X ι → A) (x : X)
    (μ ν : ι) :
    covPathGens e W h x (stapleWord μ ν false) =
      [h ⟨x, μ⟩,
        -unitaryConj (pathHolonomy e W x (stapleWord μ ν false))
          (unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (h ⟨x - e ν, ν⟩) + unitaryConj (W ⟨x - e ν, ν⟩)⁻¹
            (ξ • covariantGrad e ξ W h μ ⟨x - e ν, ν⟩)),
        -unitaryConj (pathHolonomy e W x (stapleWord μ ν false))
          (h ⟨x, μ⟩ - unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (ξ • covariantGrad e ξ W h ν ⟨x - e ν, μ⟩)),
        unitaryConj (pathHolonomy e W x (stapleWord μ ν false))
          (unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (h ⟨x - e ν, ν⟩))] := by
  have s₁ : x + e μ - e ν - e μ = x - e ν := by abel
  have s₂ : x - e ν + e μ = x + e μ - e ν := by abel
  have s₃ : x - e ν + e ν = x := by abel
  have ha : h ⟨x, μ⟩ = unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (unitaryConj (W ⟨x - e ν, ν⟩) (h ⟨x, μ⟩)) :=
    (unitaryConj_inv_unitaryConj _ _).symm
  rw [smul_covariantGrad e hξ, smul_covariantGrad e hξ, ← map_add]
  nth_rw 2 [ha]
  rw [← map_sub]
  simp only [covPathGens_cons, covPathGens_nil, pathHolonomy, stapleWord, stepTarget, ↓reduceIte,
    Bool.false_eq_true, Bool.not_false, List.map_cons, List.map_nil, covStepGen_unitary,
    stepTransport, map_neg, s₁, s₂, s₃, add_sub_cancel, sub_sub_cancel, mul_one]
  simp only [← unitaryConj_mul_apply, List.cons.injEq, and_true, true_and]
  refine ⟨by congr 3; group, by congr 3; group, by congr 2; group⟩
/-- **The basic estimate for the two staples of a link, complex increments**: for `Z` at most
`r` on the links with site in `Ξ` (the sites of the two staples of `⟨x, μ⟩` along `±ν`), `|ξ|`
times its covariant differences at most `γ` there, and staple transports of `W` within `ε` of
`1`, the holomorphic imaginary parts of the staple transports of `exp (i Z) W` differ from those
of `W` by the linearised transports up to `(64/3) r³ e^{4r} + (8 r + 16 r² e^{4r}) ε + 2 r γ +
14 r δ + 6 δ²`, `δ = γ + 2 ε r`. -/
theorem norm_staplePair_expField_mul_sub_le {ξ : ℝ} (hξ : ξ ≠ 0) (Z : LatticeLink X ι → A)
    (x : X) (μ ν : ι) {Ξ : Set X}
    (hΞ : x ∈ Ξ ∧ x + e μ ∈ Ξ ∧ x + e ν ∈ Ξ ∧ x - e ν ∈ Ξ ∧ x + e μ - e ν ∈ Ξ)
    {r γ ε : ℝ} (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z l'‖ ≤ r)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      |ξ| * ‖covariantGrad e ξ W Z ν l'‖ ≤ γ)
    (hS : ∀ b, ‖((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖∑ b : Bool, (unitsImPart (pathHolonomy e (expField Z * (Unitary.toUnits ∘ W)) x
        (stapleWord μ ν b)) - (ℑ ((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) : A) -
        covPathSum e W Z x (stapleWord μ ν b))‖ ≤
      64 / 3 * r ^ 3 * Real.exp (4 * r) + (8 * r + 16 * r ^ 2 * Real.exp (4 * r)) * ε +
        2 * r * γ + 14 * r * (γ + 2 * ε * r) + 6 * (γ + 2 * ε * r) ^ 2 := by
  obtain ⟨hx, hxμ, hxν, hxν', hxμν⟩ := hΞ
  have s₂ : x - e ν + e μ = x + e μ - e ν := by abel
  have s₃ : x - e ν + e ν = x := by abel
  set V := W ⟨x - e ν, ν⟩
  rw [Fintype.sum_bool, unitsImPart_pathHolonomy_expField_mul_sub,
    unitsImPart_pathHolonomy_expField_mul_sub]
  have hgr {ν' : ι} {l' : LatticeLink X ι} (hl' : l'.site ∈ Ξ) :
      ‖ξ • covariantGrad e ξ W Z ν' l'‖ ≤ γ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact hg ν' l' hl'
  refine norm_stapleImRemainder_add_le _ _ (hY _ hx) (hY _ hx)
    (by rw [norm_unitaryConj_apply]; exact hY _ hxν') ?_ ?_ ?_ ?_
    (hgr hx) (hgr hx) (by rw [norm_unitaryConj_apply]; exact hgr hxν')
    (by rw [norm_unitaryConj_apply]; exact hgr hxν') ?_ (hS true) (hS false)
    (covPathGens_stapleWord_true e W hξ Z x μ ν) (covPathGens_stapleWord_false e W hξ Z x μ ν)
  · rw [smul_covariantGrad e hξ, add_sub_cancel, norm_unitaryConj_apply]
    exact hY _ hxμ
  · rw [smul_covariantGrad e hξ, add_sub_cancel, norm_unitaryConj_apply]
    exact hY _ hxν
  · rw [← map_add, norm_unitaryConj_apply, smul_covariantGrad e hξ, add_sub_cancel,
      norm_unitaryConj_apply]
    exact hY _ (by simpa [s₂] using hxμν)
  · have e₄ : Z ⟨x, μ⟩ - unitaryConj V⁻¹ (ξ • covariantGrad e ξ W Z ν ⟨x - e ν, μ⟩) =
        unitaryConj V⁻¹ (Z ⟨x - e ν, μ⟩) := by
      rw [smul_covariantGrad e hξ, map_sub]
      simp only [s₃]
      rw [unitaryConj_inv_unitaryConj]
      abel
    rw [e₄, norm_unitaryConj_apply]
    exact hY _ hxν'
  · have e₅ : Z ⟨x, ν⟩ - unitaryConj V⁻¹ (Z ⟨x - e ν, ν⟩) =
        unitaryConj V⁻¹ (ξ • covariantGrad e ξ W Z ν ⟨x - e ν, ν⟩) := by
      rw [smul_covariantGrad e hξ, map_sub]
      simp only [s₃]
      rw [unitaryConj_inv_unitaryConj]
    rw [e₅, norm_unitaryConj_apply]
    exact hgr hxν'

end Staple

/-! ### The staples of a link at a background group -/

section StapleGroup

variable [AddCommGroup X] (e : ι → X) {Γ : Type*} [Group Γ] [MulAction Γ A]
  [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ)

omit [IsScalarTower Γ A A] in
/-- The transport along one step and its inverse are at most `R` if `W^{±1} • 1` is at most `R`
on the link of the step. -/
theorem norm_stepTransport_smul_one_le (x : X) (s : ι × Bool) {R : ℝ}
    (hR : ‖W (stepLink e x s) • (1 : A)‖ ≤ R ∧ ‖(W (stepLink e x s))⁻¹ • (1 : A)‖ ≤ R) :
    ‖stepTransport e W x s • (1 : A)‖ ≤ R ∧ ‖(stepTransport e W x s)⁻¹ • (1 : A)‖ ≤ R := by
  obtain ⟨μ, _ | _⟩ := s
  · simpa [stepTransport, stepLink, and_comm] using hR
  · simpa [stepTransport, stepLink] using hR

/-- **The transport along a word and its inverse are at most `R^m`**, `m` the length of the word,
if `W^{±1} • 1` is at most `R` on its links. -/
theorem norm_pathHolonomy_smul_one_le (x : X) (w : List (ι × Bool)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ l ∈ pathLinks e x w, ‖W l • (1 : A)‖ ≤ R ∧ ‖(W l)⁻¹ • (1 : A)‖ ≤ R) :
    ‖pathHolonomy e W x w • (1 : A)‖ ≤ R ^ w.length ∧
      ‖(pathHolonomy e W x w)⁻¹ • (1 : A)‖ ≤ R ^ w.length := by
  induction w generalizing x with
  | nil =>
    simp only [pathHolonomy_nil, inv_one, one_smul, List.length_nil, pow_zero, and_self]
    nontriviality A
    rw [CStarRing.norm_one]
  | cons s w ih =>
    obtain ⟨h₁, h₂⟩ := ih (stepTarget e x s) fun l hl ↦ hR l (by simp [hl])
    have hst := norm_stepTransport_smul_one_le e W x s (hR _ (by simp))
    rw [pathHolonomy_cons, mul_inv_rev, mul_smul, mul_smul,
      ← smul_one_mul (stepTransport e W x s), ← smul_one_mul (pathHolonomy e W _ w)⁻¹,
      List.length_cons, pow_succ']
    exact ⟨(norm_mul_le _ _).trans (mul_le_mul hst.1 h₁ (norm_nonneg _) hR0),
      (norm_mul_le _ _).trans ((mul_le_mul h₂ hst.2 (norm_nonneg _) (pow_nonneg hR0 _)).trans_eq
        (mul_comm _ _))⟩

/-- **The covariant generators of a word are at most `R^{2m} r`** for a field at most `r` and
`W^{±1} • 1` at most `R ≥ 1` on its links: the `k`-th is transported along `k - 1` links. -/
theorem norm_le_of_mem_covPathGens (h : LatticeLink X ι → A) (x : X) (w : List (ι × Bool))
    {R r : ℝ} (hR : 1 ≤ R)
    (hW : ∀ l ∈ pathLinks e x w, ‖W l • (1 : A)‖ ≤ R ∧ ‖(W l)⁻¹ • (1 : A)‖ ≤ R)
    (hh : ∀ l ∈ pathLinks e x w, ‖h l‖ ≤ r) {g : A} (hg : g ∈ covPathGens e W h x w) :
    ‖g‖ ≤ R ^ (2 * w.length) * r := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  induction w generalizing x g with
  | nil => simp at hg
  | cons s w ih =>
    have hst := norm_stepTransport_smul_one_le e W x s (hW _ (by simp))
    have hr := hh (stepLink e x s) (by simp)
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
    rw [covPathGens, List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | ⟨g', hg', rfl⟩
    · have hgen : ‖covStepGen e W h x s‖ ≤ R ^ 2 * r := by
        obtain ⟨μ, _ | _⟩ := s
        · have hs := hW (stepLink e x (μ, false)) (by simp)
          simp only [stepLink, Bool.false_eq_true, ↓reduceIte] at hs hr
          simp only [covStepGen, Bool.false_eq_true, ↓reduceIte, norm_neg]
          refine (ConjAct.norm_smulOneHom_smul_le _ _).trans ?_
          rw [inv_inv]
          have := mul_le_mul (mul_le_mul hs.2 hr (norm_nonneg _) hR0) hs.1 (norm_nonneg _)
            (mul_nonneg hR0 hr0)
          nlinarith
        · simp only [stepLink, ↓reduceIte] at hr
          simp only [covStepGen, ↓reduceIte]
          nlinarith [one_le_pow₀ (n := 2) hR]
      refine hgen.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR ?_) hr0)
      simp only [List.length_cons]
      omega
    · have ih' := ih (stepTarget e x s) (fun l hl ↦ hW l (by simp [hl]))
        (fun l hl ↦ hh l (by simp [hl])) hg'
      refine (ConjAct.norm_smulOneHom_smul_le _ _).trans ?_
      have k := mul_le_mul (mul_le_mul hst.1 ih' (norm_nonneg _) hR0) hst.2 (norm_nonneg _)
        (mul_nonneg hR0 (mul_nonneg (pow_nonneg hR0 _) hr0))
      refine k.trans (le_of_eq ?_)
      rw [List.length_cons]
      ring

/-- **The holomorphic imaginary part along a word, from its expansion** (rs19 §31.1): at a
background in `Γ` with `‖W^{±1} • 1‖ ≤ R` on the links of `w` and `W_w^{±1} • 1` within `ε` of `1`,
`stapleImRemainder (covPathGens) W_w = -(2i)⁻¹ (f''(0) - (∑ gₖ)²) + Y` with
`‖Y‖ ≤ R^m (e^σ - 1 - σ - σ² / 2) + ε σ_g + ε σ_g² / 2`, `σ = ∑ ‖Z‖` over the links,
`σ_g = ∑ ‖gₖ‖`. -/
theorem exists_stapleImRemainder_covPathGens_eq (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) {R ε : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ l ∈ pathLinks e x w, ‖W l • (1 : A)‖ ≤ R ∧ ‖(W l)⁻¹ • (1 : A)‖ ≤ R)
    (hS : ‖pathHolonomy e W x w • (1 : A) - 1‖ ≤ ε)
    (hSi : ‖(pathHolonomy e W x w)⁻¹ • (1 : A) - 1‖ ≤ ε) :
    ∃ Y : A, stapleImRemainder (covPathGens e W Z x w) (pathHolonomy e W x w) =
        -((2 * I)⁻¹ • (List.expProdDeriv₂ (covPathGens e W Z x w) -
          (covPathGens e W Z x w).sum * (covPathGens e W Z x w).sum)) + Y ∧
      ‖Y‖ ≤ R ^ w.length * (Real.exp ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum - 1 -
          ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum -
          ((pathLinks e x w).map fun l ↦ ‖Z l‖).sum ^ 2 / 2) +
        ε * ((covPathGens e W Z x w).map (‖·‖)).sum +
        ε * (((covPathGens e W Z x w).map (‖·‖)).sum ^ 2 / 2) := by
  refine exists_stapleImRemainder_eq_of_taylor _ _ hS hSi ?_ ?_
  · rw [← coe_pathHolonomy_expField_mul_smul]
    exact norm_coe_pathHolonomy_expField_mul_smul_sub_le e W Z x w hR0 hR
  · rw [← coe_pathHolonomy_expField_mul_smul_inv]
    exact norm_coe_pathHolonomy_expField_mul_smul_inv_sub_le e W Z x w hR0 hR

/-- **The covariant generators of the staple along `+ν`** at a background in `Γ`:
`(h(x, μ), Ad_{W(x, μ)} h(x + e μ, ν), -Ad_P Ad_{W(x, ν)} h(x + e ν, μ), -Ad_P h(x, ν))`, `P` the
transport around the staple. -/
theorem covPathGens_stapleWord_true_smul (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    covPathGens e W h x (stapleWord μ ν true) =
      [h ⟨x, μ⟩, ConjAct.smulOneHom A (W ⟨x, μ⟩) • h ⟨x + e μ, ν⟩,
        -(ConjAct.smulOneHom A (pathHolonomy e W x (stapleWord μ ν true)) •
          ConjAct.smulOneHom A (W ⟨x, ν⟩) • h ⟨x + e ν, μ⟩),
        -(ConjAct.smulOneHom A (pathHolonomy e W x (stapleWord μ ν true)) • h ⟨x, ν⟩)] := by
  have s₁ : x + e μ + e ν - e μ = x + e ν := by abel
  have s₂ : x + e ν - e ν = x := by abel
  simp only [covPathGens, stapleWord, stepTarget, covStepGen, stepTransport, pathHolonomy,
    ↓reduceIte, Bool.false_eq_true, Bool.not_true, List.map_cons, List.map_nil, s₁, s₂,
    smul_neg, ← mul_smul, ← map_mul, mul_one]
  simp only [List.cons.injEq, and_true, true_and]
  congr 3
  group

/-- **The covariant generators of the staple along `-ν`** at a background in `Γ`:
`(h(x, μ), -Ad_{W(x, μ) W(y, ν)⁻¹} h(y, ν), -Ad_T h(x - e ν, μ), Ad_T h(x - e ν, ν))`,
`y = x + e μ - e ν`, `T = W(x, μ) W(y, ν)⁻¹ W(x - e ν, μ)⁻¹`. -/
theorem covPathGens_stapleWord_false_smul (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    covPathGens e W h x (stapleWord μ ν false) =
      [h ⟨x, μ⟩,
        -(ConjAct.smulOneHom A (W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹) • h ⟨x + e μ - e ν, ν⟩),
        -(ConjAct.smulOneHom A (W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹ * (W ⟨x - e ν, μ⟩)⁻¹) •
          h ⟨x - e ν, μ⟩),
        ConjAct.smulOneHom A (W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹ * (W ⟨x - e ν, μ⟩)⁻¹) •
          h ⟨x - e ν, ν⟩] := by
  have s₁ : x + e μ - e ν - e μ = x - e ν := by abel
  simp only [covPathGens, stapleWord, stepTarget, covStepGen, stepTransport, ↓reduceIte,
    Bool.false_eq_true, Bool.not_false, List.map_cons, List.map_nil, s₁, smul_neg,
    ← mul_smul, ← map_mul, mul_assoc]

/-- The links of the staples of `⟨x, μ⟩` along `±ν` have sites in `Ξ` if `x`, `x + e μ`,
`x ± e ν`, `x + e μ - e ν` are in `Ξ`. -/
theorem site_mem_of_mem_pathLinks_stapleWord {x : X} {μ ν : ι} {Ξ : Set X}
    (hΞ : x ∈ Ξ ∧ x + e μ ∈ Ξ ∧ x + e ν ∈ Ξ ∧ x - e ν ∈ Ξ ∧ x + e μ - e ν ∈ Ξ) (b : Bool)
    {l : LatticeLink X ι} (hl : l ∈ pathLinks e x (stapleWord μ ν b)) : l.site ∈ Ξ := by
  obtain ⟨hx, hxμ, hxν, hxν', hxμν⟩ := hΞ
  have s₁ : x + e μ + e ν - e μ = x + e ν := by abel
  have s₂ : x + e ν - e ν = x := by abel
  have s₃ : x + e μ - e ν - e μ = x - e ν := by abel
  cases b <;> simp only [stapleWord, pathLinks, stepLink, stepTarget, ↓reduceIte,
    Bool.false_eq_true, Bool.not_false, Bool.not_true, List.mem_cons, List.not_mem_nil,
    or_false, s₁, s₂, s₃] at hl <;> rcases hl with rfl | rfl | rfl | rfl <;> assumption

/-- The staples of a link along its own direction have zero linearised transport, at a background
in `Γ`. -/
theorem covPathSum_stapleWord_self_smul (h : LatticeLink X ι → A) (x : X) (μ : ι) (b : Bool) :
    covPathSum e W h x (stapleWord μ μ b) = 0 := by
  rw [← sum_covPathGens]
  cases b
  · rw [covPathGens_stapleWord_false_smul]
    simp only [add_sub_cancel_right, mul_inv_cancel, one_mul, List.sum_cons, List.sum_nil,
      map_one, one_smul]
    abel
  · rw [covPathGens_stapleWord_true_smul, pathHolonomy_stapleWord_self]
    simp only [map_one, one_smul, List.sum_cons, List.sum_nil]
    abel

/-- The staples of a link along its own direction contribute nothing to the current, at a
background in `Γ`. -/
theorem sum_unitsImPart_stapleWord_self_sub_smul (Z : LatticeLink X ι → A) (x : X) (μ : ι) :
    ∑ b : Bool, (unitsImPart (pathHolonomy e (expField Z *
        ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x (stapleWord μ μ b)) -
        unitsImPart (A := A) (pathHolonomy e W x (stapleWord μ μ b)) -
        covPathSum e W Z x (stapleWord μ μ b)) = 0 := by
  simp only [pathHolonomy_stapleWord_self, covPathSum_stapleWord_self_smul, unitsImPart_one,
    sub_self, Finset.sum_const_zero]

/-- **Two staples of a link, from their four-letter expansions** (rs19 §31.1): for the words
`(a, a₂, -a₃, -a₄)` and `(a, a₂', -a₃', -a₄')` with `a, a₂, a₃, a₂', a₃'` at most `H`, the sum
of `-(2i)⁻¹ (f''(0) - (∑)²) + Y` over the two is at most `2 ‖a‖ ‖a₂ + a₂'‖ +
3 H (‖a₃ - a‖ + ‖a₄ - a₂‖ + ‖a₃' - a‖ + ‖a₄' - a₂'‖) + ‖Y‖ + ‖Y'‖`: the leading commutators
`[a, a₂]`, `[a, a₂']` add up to `[a, a₂ + a₂']` (the opposite-side cancellation). -/
theorem norm_staple_four_add_le {a a₂ a₃ a₄ a₂' a₃' a₄' Y Y' : A} {H : ℝ} (ha : ‖a‖ ≤ H)
    (h₂ : ‖a₂‖ ≤ H) (h₃ : ‖a₃‖ ≤ H) (h₂' : ‖a₂'‖ ≤ H) (h₃' : ‖a₃'‖ ≤ H) :
    ‖(-((2 * I)⁻¹ • (List.expProdDeriv₂ [a, a₂, -a₃, -a₄] -
          [a, a₂, -a₃, -a₄].sum * [a, a₂, -a₃, -a₄].sum)) + Y) +
        (-((2 * I)⁻¹ • (List.expProdDeriv₂ [a, a₂', -a₃', -a₄'] -
          [a, a₂', -a₃', -a₄'].sum * [a, a₂', -a₃', -a₄'].sum)) + Y')‖ ≤
      2 * ‖a‖ * ‖a₂ + a₂'‖ +
        3 * H * (‖a₃ - a‖ + ‖a₄ - a₂‖ + (‖a₃' - a‖ + ‖a₄' - a₂'‖)) + ‖Y‖ + ‖Y'‖ := by
  have k₁ := List.norm_expProdDeriv₂_four_sub_le (a₄ := a₄) ha h₂ h₃
  have k₂ := List.norm_expProdDeriv₂_four_sub_le (a₄ := a₄') ha h₂' h₃'
  set C := List.expProdDeriv₂ [a, a₂, -a₃, -a₄] - [a, a₂, -a₃, -a₄].sum * [a, a₂, -a₃, -a₄].sum
  set C' := List.expProdDeriv₂ [a, a₂', -a₃', -a₄'] -
    [a, a₂', -a₃', -a₄'].sum * [a, a₂', -a₃', -a₄'].sum
  have e : (-((2 * I)⁻¹ • C) + Y) + (-((2 * I)⁻¹ • C') + Y') =
      -((2 * I)⁻¹ • (2 • (a * (a₂ + a₂') - (a₂ + a₂') * a))) -
        (2 * I)⁻¹ • ((C - 2 • (a * a₂ - a₂ * a)) + (C' - 2 • (a * a₂' - a₂' * a))) +
        (Y + Y') := by
    simp only [mul_add, add_mul, smul_add, smul_sub]
    abel
  rw [e]
  have hn : ‖(2 * I : ℂ)⁻¹‖ = 2⁻¹ := by simp
  have m₁ : ‖(2 * I)⁻¹ • (2 • (a * (a₂ + a₂') - (a₂ + a₂') * a))‖ ≤ 2 * ‖a‖ * ‖a₂ + a₂'‖ := by
    rw [norm_smul, hn]
    have : ‖2 • (a * (a₂ + a₂') - (a₂ + a₂') * a)‖ ≤ (2 : ℕ) * ‖a * (a₂ + a₂') - (a₂ + a₂') * a‖ :=
      norm_nsmul_le
    have := norm_sub_le (a * (a₂ + a₂')) ((a₂ + a₂') * a)
    have := norm_mul_le a (a₂ + a₂')
    have := norm_mul_le (a₂ + a₂') a
    push_cast at *
    nlinarith
  have m₂ : ‖(2 * I)⁻¹ • ((C - 2 • (a * a₂ - a₂ * a)) + (C' - 2 • (a * a₂' - a₂' * a)))‖ ≤
      3 * H * (‖a₃ - a‖ + ‖a₄ - a₂‖ + (‖a₃' - a‖ + ‖a₄' - a₂'‖)) := by
    rw [norm_smul, hn]
    have := norm_add_le (C - 2 • (a * a₂ - a₂ * a)) (C' - 2 • (a * a₂' - a₂' * a))
    nlinarith
  have := norm_add_le (-((2 * I)⁻¹ • (2 • (a * (a₂ + a₂') - (a₂ + a₂') * a))) -
    (2 * I)⁻¹ • ((C - 2 • (a * a₂ - a₂ * a)) + (C' - 2 • (a * a₂' - a₂' * a)))) (Y + Y')
  have := norm_sub_le (-((2 * I)⁻¹ • (2 • (a * (a₂ + a₂') - (a₂ + a₂') * a))))
    ((2 * I)⁻¹ • ((C - 2 • (a * a₂ - a₂ * a)) + (C' - 2 • (a * a₂' - a₂' * a))))
  have := norm_add_le Y Y'
  rw [norm_neg] at *
  linarith

/-- **The basic estimate for the two staples of a link at a complex background** (rs19 §31.1,
(R4-38)–(R4-39)): at a background in `Γ` with `‖W^{±1} • 1‖ ≤ R`, `1 ≤ R`, on the links with
site in `Ξ` (the sites of the staples of `⟨x, μ⟩` along `±ν`), the two staple transports and their
inverses within `ε` of `1`, `Z` at most `r` and `|ξ|` times its covariant differences at most `γ`
there, the holomorphic imaginary parts of the staple transports of `exp (i Z) W` differ from those
of `W` and from the linearised transports by at most
`R²⁰ ((64/3) r³ e^{4r} + 8 ε r + 34 ε r² + 14 r γ)`. The cubic term is the remainder of the
original words (`exists_stapleImRemainder_covPathGens_eq`), the commutator errors are linear in
the differences of the letters (`norm_staple_four_add_le`), `‖Ad_P - 1‖ ≤ (R⁴ + 1) ε`. -/
theorem norm_staplePair_expField_mul_smul_sub_le {ξ : ℝ} (hξ : ξ ≠ 0) (Z : LatticeLink X ι → A)
    (x : X) (μ ν : ι) {Ξ : Set X}
    (hΞ : x ∈ Ξ ∧ x + e μ ∈ Ξ ∧ x + e ν ∈ Ξ ∧ x - e ν ∈ Ξ ∧ x + e μ - e ν ∈ Ξ)
    {R r γ ε : ℝ} (hR : 1 ≤ R)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z l'‖ ≤ r)
    (hg : ∀ (ν' : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      |ξ| * ‖covariantGrad e ξ W Z ν' l'‖ ≤ γ)
    (hS : ∀ b, ‖pathHolonomy e W x (stapleWord μ ν b) • (1 : A) - 1‖ ≤ ε ∧
      ‖(pathHolonomy e W x (stapleWord μ ν b))⁻¹ • (1 : A) - 1‖ ≤ ε) :
    ‖∑ b : Bool, (unitsImPart (pathHolonomy e (expField Z *
        ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x (stapleWord μ ν b)) -
        unitsImPart (A := A) (pathHolonomy e W x (stapleWord μ ν b)) -
        covPathSum e W Z x (stapleWord μ ν b))‖ ≤
      R ^ 20 * (64 / 3 * r ^ 3 * Real.exp (4 * r) + 8 * ε * r + 34 * ε * r ^ 2 + 14 * r * γ) := by
  have hΞ' := hΞ
  obtain ⟨hx, hxμ, hxν, hxν', hxμν⟩ := hΞ
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hY ⟨x, μ⟩ hx)
  have hγ0 : 0 ≤ γ := (mul_nonneg (abs_nonneg ξ) (norm_nonneg _)).trans (hg μ ⟨x, μ⟩ hx)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hS true).1
  have hWb (b : Bool) : ∀ l ∈ pathLinks e x (stapleWord μ ν b),
      ‖W l • (1 : A)‖ ≤ R ∧ ‖(W l)⁻¹ • (1 : A)‖ ≤ R :=
    fun l hl ↦ hW l (site_mem_of_mem_pathLinks_stapleWord e hΞ' b hl)
  have hYb (b : Bool) : ∀ l ∈ pathLinks e x (stapleWord μ ν b), ‖Z l‖ ≤ r :=
    fun l hl ↦ hY l (site_mem_of_mem_pathLinks_stapleWord e hΞ' b hl)
  -- the letters, at most `R⁸ r`
  have hlet (b : Bool) {g : A} (hgm : g ∈ covPathGens e W Z x (stapleWord μ ν b)) :
      ‖g‖ ≤ R ^ 8 * r :=
    norm_le_of_mem_covPathGens e W Z x (stapleWord μ ν b) hR (hWb b) (hYb b) hgm
  have hlen (b : Bool) : (covPathGens e W Z x (stapleWord μ ν b)).length = 4 := by
    cases b
    · rw [covPathGens_stapleWord_false_smul]; rfl
    · rw [covPathGens_stapleWord_true_smul]; rfl
  have hσG (b : Bool) : ((covPathGens e W Z x (stapleWord μ ν b)).map (‖·‖)).sum ≤
      4 * (R ^ 8 * r) := by
    have h := List.sum_le_length_nsmul ((covPathGens e W Z x (stapleWord μ ν b)).map (‖·‖))
      (R ^ 8 * r) (by simpa using fun g hgm ↦ hlet b hgm)
    rwa [List.length_map, hlen, nsmul_eq_mul, Nat.cast_ofNat] at h
  have hσZ (b : Bool) : ((pathLinks e x (stapleWord μ ν b)).map fun l ↦ ‖Z l‖).sum ≤ 4 * r := by
    have h := List.sum_le_length_nsmul ((pathLinks e x (stapleWord μ ν b)).map fun l ↦ ‖Z l‖) r
      (by simpa using hYb b)
    have hl : (pathLinks e x (stapleWord μ ν b)).length = 4 := by cases b <;> rfl
    rwa [List.length_map, hl, nsmul_eq_mul, Nat.cast_ofNat] at h
  -- each staple from the expansion of its word
  have hYgen (b : Bool) : ∃ Y : A,
      stapleImRemainder (covPathGens e W Z x (stapleWord μ ν b))
        (pathHolonomy e W x (stapleWord μ ν b)) =
        -((2 * I)⁻¹ • (List.expProdDeriv₂ (covPathGens e W Z x (stapleWord μ ν b)) -
          (covPathGens e W Z x (stapleWord μ ν b)).sum *
            (covPathGens e W Z x (stapleWord μ ν b)).sum)) + Y ∧
      ‖Y‖ ≤ R ^ 4 * (32 / 3 * r ^ 3 * Real.exp (4 * r)) + 4 * R ^ 8 * ε * r +
        8 * R ^ 16 * ε * r ^ 2 := by
    obtain ⟨Y, hY₁, hY₂⟩ := exists_stapleImRemainder_covPathGens_eq e W Z x (stapleWord μ ν b)
      hR0 (hWb b) (hS b).1 (hS b).2
    refine ⟨Y, hY₁, hY₂.trans ?_⟩
    set σ := ((pathLinks e x (stapleWord μ ν b)).map fun l ↦ ‖Z l‖).sum
    set σG := ((covPathGens e W Z x (stapleWord μ ν b)).map (‖·‖)).sum
    have hσ0 : 0 ≤ σ := List.sum_nonneg (by simp)
    have hσG0 : 0 ≤ σG := List.sum_nonneg (by simp)
    have t₁ := Real.exp_sub_one_sub_sub_le_mul_exp hσ0
    have t₂ := pow_mul_exp_le_of_le 3 hσ0 (hσZ b)
    have t₃ := hσG b
    have hl4 : (stapleWord μ ν b).length = 4 := by cases b <;> rfl
    rw [hl4]
    have k₁ : R ^ 4 * (Real.exp σ - 1 - σ - σ ^ 2 / 2) ≤
        R ^ 4 * (32 / 3 * r ^ 3 * Real.exp (4 * r)) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hR0 4)
      nlinarith
    have k₂ : ε * σG ≤ 4 * R ^ 8 * ε * r := by nlinarith
    have k₃ : ε * (σG ^ 2 / 2) ≤ 8 * R ^ 16 * ε * r ^ 2 := by
      have := mul_le_mul t₃ t₃ hσG0 (by positivity)
      nlinarith
    linarith
  obtain ⟨Yt, hYt, hYtn⟩ := hYgen true
  obtain ⟨Yf, hYf, hYfn⟩ := hYgen false
  rw [Fintype.sum_bool, unitsImPart_pathHolonomy_expField_mul_sub_smul,
    unitsImPart_pathHolonomy_expField_mul_sub_smul, hYt, hYf]
  -- the letters of the two words
  have hGt := covPathGens_stapleWord_true_smul e W Z x μ ν
  have hGf := covPathGens_stapleWord_false_smul e W Z x μ ν
  rw [← neg_neg (ConjAct.smulOneHom A (W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹ *
    (W ⟨x - e ν, μ⟩)⁻¹) • Z ⟨x - e ν, ν⟩)] at hGf
  have memt (g : A) (hgm : g ∈ covPathGens e W Z x (stapleWord μ ν true)) : ‖g‖ ≤ R ^ 8 * r :=
    hlet true hgm
  have memf (g : A) (hgm : g ∈ covPathGens e W Z x (stapleWord μ ν false)) : ‖g‖ ≤ R ^ 8 * r :=
    hlet false hgm
  rw [hGt] at memt
  rw [hGf] at memf
  rw [hGt, hGf]
  refine (norm_staple_four_add_le (H := R ^ 8 * r) (memt _ (by simp)) (memt _ (by simp))
    (by rw [← norm_neg]; exact memt _ (by simp)) (memf _ (by simp))
    (by rw [← norm_neg]; exact memf _ (by simp))).trans ?_
  -- the adjoint transports
  have hAd (g : Γ) (h₁ : ‖g • (1 : A)‖ ≤ R) (h₂ : ‖g⁻¹ • (1 : A)‖ ≤ R) (z : A) :
      ‖ConjAct.smulOneHom A g • z‖ ≤ R ^ 2 * ‖z‖ := by
    refine (ConjAct.norm_smulOneHom_smul_le g z).trans ?_
    have := mul_le_mul (mul_le_mul h₁ (le_refl ‖z‖) (norm_nonneg _) hR0) h₂ (norm_nonneg _)
      (mul_nonneg hR0 (norm_nonneg _))
    nlinarith
  have hWl (l' : LatticeLink X ι) (hl : l'.site ∈ Ξ) (z : A) :
      ‖ConjAct.smulOneHom A (W l') • z‖ ≤ R ^ 2 * ‖z‖ := hAd _ (hW l' hl).1 (hW l' hl).2 z
  have hWl' (l' : LatticeLink X ι) (hl : l'.site ∈ Ξ) (z : A) :
      ‖ConjAct.smulOneHom A (W l')⁻¹ • z‖ ≤ R ^ 2 * ‖z‖ :=
    hAd _ (hW l' hl).2 (by rw [inv_inv]; exact (hW l' hl).1) z
  have hcost (b : Bool) (z : A) :
      ‖ConjAct.smulOneHom A (pathHolonomy e W x (stapleWord μ ν b)) • z - z‖ ≤
        (R ^ 4 + 1) * ε * ‖z‖ := by
    refine (ConjAct.norm_smulOneHom_smul_sub_le _ z).trans ?_
    have hP := (norm_pathHolonomy_smul_one_le e W x (stapleWord μ ν b) hR0 (hWb b)).2
    have hl4 : (stapleWord μ ν b).length = 4 := by cases b <;> rfl
    rw [hl4] at hP
    have k₁ := mul_le_mul (mul_le_mul (hS b).1 (le_refl ‖z‖) (norm_nonneg _) hε0) hP
      (norm_nonneg _) (mul_nonneg hε0 (norm_nonneg _))
    have k₂ := mul_le_mul_of_nonneg_left (hS b).2 (norm_nonneg z)
    nlinarith
  have hgr {ν' : ι} {l' : LatticeLink X ι} (hl : l'.site ∈ Ξ) :
      ‖ξ • covariantGrad e ξ W Z ν' l'‖ ≤ γ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact hg ν' l' hl
  have hgrad (ν' : ι) (y : X) (κ : ι) : ξ • covariantGrad e ξ W Z ν' ⟨y, κ⟩ =
      ConjAct.smulOneHom A (W ⟨y, ν'⟩) • Z ⟨y + e ν', κ⟩ - Z ⟨y, κ⟩ := by
    rw [covariantGrad_apply_smul, smul_smul, mul_inv_cancel₀ hξ, one_smul]
  have s₁ : x + e μ - e ν + e ν = x + e μ := by abel
  have s₂ : x - e ν + e ν = x := by abel
  have s₃ : x - e ν + e μ = x + e μ - e ν := by abel
  set P := pathHolonomy e W x (stapleWord μ ν true)
  set Pf := pathHolonomy e W x (stapleWord μ ν false) with hPf
  set T := W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹ * (W ⟨x - e ν, μ⟩)⁻¹ with hT
  have hTP : T = Pf * (W ⟨x - e ν, ν⟩)⁻¹ := by
    rw [hPf, pathHolonomy_stapleWord_false_eq, hT]
    group
  -- the leading commutators: `a₂ + a₂' = Ad Ad (ξ ∇_ν Z(y, ν))`
  have hmain : ‖ConjAct.smulOneHom A (W ⟨x, μ⟩) • Z ⟨x + e μ, ν⟩ +
      -(ConjAct.smulOneHom A (W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹) • Z ⟨x + e μ - e ν, ν⟩)‖ ≤
      R ^ 4 * γ := by
    have e₁ : ConjAct.smulOneHom A (W ⟨x, μ⟩) • Z ⟨x + e μ, ν⟩ +
        -(ConjAct.smulOneHom A (W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹) • Z ⟨x + e μ - e ν, ν⟩) =
        ConjAct.smulOneHom A (W ⟨x, μ⟩) • ConjAct.smulOneHom A (W ⟨x + e μ - e ν, ν⟩)⁻¹ •
          (ξ • covariantGrad e ξ W Z ν ⟨x + e μ - e ν, ν⟩) := by
      rw [hgrad, s₁]
      simp only [smul_sub, smul_smul, ← map_mul, inv_mul_cancel, mul_one]
      abel
    rw [e₁]
    refine (hWl ⟨x, μ⟩ hx _).trans ?_
    have := hWl' ⟨x + e μ - e ν, ν⟩ hxμν (ξ • covariantGrad e ξ W Z ν ⟨x + e μ - e ν, ν⟩)
    have := hgr (ν' := ν) (l' := ⟨x + e μ - e ν, ν⟩) hxμν
    have h2 : R ^ 2 * (R ^ 2 * ‖ξ • covariantGrad e ξ W Z ν ⟨x + e μ - e ν, ν⟩‖) ≤
        R ^ 2 * (R ^ 2 * γ) := by gcongr
    nlinarith
  -- the differences of the letters (rs19 (R4-39))
  have hut : ‖ConjAct.smulOneHom A P • ConjAct.smulOneHom A (W ⟨x, ν⟩) • Z ⟨x + e ν, μ⟩ -
      Z ⟨x, μ⟩‖ ≤ (R ^ 4 + 1) * ε * (R ^ 2 * r) + γ := by
    have hb := (hWl ⟨x, ν⟩ hx (Z ⟨x + e ν, μ⟩)).trans
      (mul_le_mul_of_nonneg_left (hY ⟨x + e ν, μ⟩ hxν) (sq_nonneg R))
    set bt := ConjAct.smulOneHom A (W ⟨x, ν⟩) • Z ⟨x + e ν, μ⟩
    have e₁ : ConjAct.smulOneHom A P • bt - Z ⟨x, μ⟩ =
        (ConjAct.smulOneHom A P • bt - bt) + ξ • covariantGrad e ξ W Z ν ⟨x, μ⟩ := by
      rw [hgrad]
      abel
    rw [e₁]
    refine (norm_add_le _ _).trans (add_le_add ((hcost true bt).trans ?_) (hgr hx))
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hvt : ‖ConjAct.smulOneHom A P • Z ⟨x, ν⟩ -
      ConjAct.smulOneHom A (W ⟨x, μ⟩) • Z ⟨x + e μ, ν⟩‖ ≤ (R ^ 4 + 1) * ε * r + γ := by
    have e₁ : ConjAct.smulOneHom A P • Z ⟨x, ν⟩ -
        ConjAct.smulOneHom A (W ⟨x, μ⟩) • Z ⟨x + e μ, ν⟩ =
        (ConjAct.smulOneHom A P • Z ⟨x, ν⟩ - Z ⟨x, ν⟩) - ξ • covariantGrad e ξ W Z μ ⟨x, ν⟩ := by
      rw [hgrad]
      abel
    rw [e₁]
    refine (norm_sub_le _ _).trans (add_le_add ((hcost true _).trans ?_) (hgr hx))
    exact mul_le_mul_of_nonneg_left (hY ⟨x, ν⟩ hx) (by positivity)
  have huf : ‖ConjAct.smulOneHom A T • Z ⟨x - e ν, μ⟩ - Z ⟨x, μ⟩‖ ≤
      (R ^ 4 + 1) * ε * (R ^ 2 * r) + R ^ 2 * γ := by
    have hb := (hWl' ⟨x - e ν, ν⟩ hxν' (Z ⟨x - e ν, μ⟩)).trans
      (mul_le_mul_of_nonneg_left (hY ⟨x - e ν, μ⟩ hxν') (sq_nonneg R))
    have e₁ : ConjAct.smulOneHom A T • Z ⟨x - e ν, μ⟩ - Z ⟨x, μ⟩ =
        (ConjAct.smulOneHom A Pf • ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩)⁻¹ • Z ⟨x - e ν, μ⟩ -
          ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩)⁻¹ • Z ⟨x - e ν, μ⟩) -
          ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩)⁻¹ •
            (ξ • covariantGrad e ξ W Z ν ⟨x - e ν, μ⟩) := by
      rw [hTP, hgrad, s₂]
      simp only [smul_sub, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      abel
    rw [e₁]
    refine (norm_sub_le _ _).trans (add_le_add ((hcost false _).trans ?_)
      ((hWl' ⟨x - e ν, ν⟩ hxν' _).trans
        (mul_le_mul_of_nonneg_left (hgr hxν') (sq_nonneg R))))
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hvf : ‖-(ConjAct.smulOneHom A T • Z ⟨x - e ν, ν⟩) -
      -(ConjAct.smulOneHom A (W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹) • Z ⟨x + e μ - e ν, ν⟩)‖ ≤
      R ^ 6 * γ := by
    have e₁ : -(ConjAct.smulOneHom A T • Z ⟨x - e ν, ν⟩) -
        -(ConjAct.smulOneHom A (W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹) • Z ⟨x + e μ - e ν, ν⟩) =
        ConjAct.smulOneHom A (W ⟨x, μ⟩) • ConjAct.smulOneHom A (W ⟨x + e μ - e ν, ν⟩)⁻¹ •
          ConjAct.smulOneHom A (W ⟨x - e ν, μ⟩)⁻¹ •
            (ξ • covariantGrad e ξ W Z μ ⟨x - e ν, ν⟩) := by
      rw [hT, hgrad, s₃]
      simp only [smul_sub, smul_smul, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
      abel
    rw [e₁]
    refine (hWl ⟨x, μ⟩ hx _).trans ?_
    have k₁ := hWl' ⟨x + e μ - e ν, ν⟩ hxμν (ConjAct.smulOneHom A (W ⟨x - e ν, μ⟩)⁻¹ •
      (ξ • covariantGrad e ξ W Z μ ⟨x - e ν, ν⟩))
    have k₂ := hWl' ⟨x - e ν, μ⟩ hxν' (ξ • covariantGrad e ξ W Z μ ⟨x - e ν, ν⟩)
    have k₃ := hgr (ν' := μ) (l' := ⟨x - e ν, ν⟩) hxν'
    have q₁ := mul_le_mul_of_nonneg_left (k₂.trans (mul_le_mul_of_nonneg_left k₃ (sq_nonneg R)))
      (sq_nonneg R)
    have q₂ := mul_le_mul_of_nonneg_left (k₁.trans q₁) (sq_nonneg R)
    nlinarith
  -- the arithmetic
  have q₂ : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have q₄ : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
  have q₆ : R ^ 4 ≤ R ^ 6 := pow_le_pow_right₀ hR (by norm_num)
  have hεr : 0 ≤ ε * r := mul_nonneg hε0 hr0
  have huv : ‖ConjAct.smulOneHom A P • ConjAct.smulOneHom A (W ⟨x, ν⟩) • Z ⟨x + e ν, μ⟩ -
        Z ⟨x, μ⟩‖ + ‖ConjAct.smulOneHom A P • Z ⟨x, ν⟩ -
        ConjAct.smulOneHom A (W ⟨x, μ⟩) • Z ⟨x + e μ, ν⟩‖ +
      (‖ConjAct.smulOneHom A T • Z ⟨x - e ν, μ⟩ - Z ⟨x, μ⟩‖ +
        ‖-(ConjAct.smulOneHom A T • Z ⟨x - e ν, ν⟩) -
          -(ConjAct.smulOneHom A (W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹) •
            Z ⟨x + e μ - e ν, ν⟩)‖) ≤ R ^ 6 * (6 * ε * r + 4 * γ) := by
    have t₁ : (R ^ 4 + 1) * ε * (R ^ 2 * r) ≤ 2 * R ^ 6 * (ε * r) := by
      have : R ^ 4 * R ^ 2 = R ^ 6 := by ring
      nlinarith [mul_le_mul_of_nonneg_right (q₂.trans (q₄.trans q₆)) hεr]
    have t₂ : (R ^ 4 + 1) * ε * r ≤ 2 * R ^ 6 * (ε * r) := by
      nlinarith [mul_le_mul_of_nonneg_right q₆ hεr,
        mul_le_mul_of_nonneg_right (q₂.trans (q₄.trans q₆)) hεr]
    have t₃ : R ^ 2 * γ ≤ R ^ 6 * γ := mul_le_mul_of_nonneg_right (q₄.trans q₆) hγ0
    have t₄ : 1 * γ ≤ R ^ 6 * γ :=
      mul_le_mul_of_nonneg_right (q₂.trans (q₄.trans q₆)) hγ0
    linarith
  have m₁ : 2 * ‖Z ⟨x, μ⟩‖ * ‖ConjAct.smulOneHom A (W ⟨x, μ⟩) • Z ⟨x + e μ, ν⟩ +
      -(ConjAct.smulOneHom A (W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹) • Z ⟨x + e μ - e ν, ν⟩)‖ ≤
      2 * r * (R ^ 4 * γ) := by
    have := mul_le_mul (hY ⟨x, μ⟩ hx) hmain (norm_nonneg _) hr0
    linarith
  have m₂ := mul_le_mul_of_nonneg_left huv (by positivity : (0 : ℝ) ≤ 3 * (R ^ 8 * r))
  have f₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by norm_num : 4 ≤ 20))
    (by positivity : (0 : ℝ) ≤ 2 * r * γ + 64 / 3 * r ^ 3 * Real.exp (4 * r))
  have f₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by norm_num : 8 ≤ 20))
    (by positivity : (0 : ℝ) ≤ 8 * ε * r)
  have f₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by norm_num : 14 ≤ 20))
    (by positivity : (0 : ℝ) ≤ 18 * ε * r ^ 2 + 12 * r * γ)
  have f₄ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by norm_num : 16 ≤ 20))
    (by positivity : (0 : ℝ) ≤ 16 * ε * r ^ 2)
  have e₁ : 3 * (R ^ 8 * r) * (R ^ 6 * (6 * ε * r + 4 * γ)) =
      R ^ 14 * (18 * ε * r ^ 2 + 12 * r * γ) := by ring
  nlinarith

/-- **(J10) for one plane at a background group** (rs19 §31.1): with `‖W^{±1} • 1‖ ≤ R`, `1 ≤ R`,
on the links with site in `Ξ` (the sites of the staples of `⟨x, μ⟩` along `±ν`), the two staple
transports and their inverses within `ε` of `1`, and `h` at most `r` there, the linearised
transports of the two staples differ from `T h(x; μ, ν) - Ad_{V⁻¹} T h(x - e ν; μ, ν)` by at most
`10 R⁸ ε r`: the difference is `∑_± (Ad_{P_±} - 1) D_±` (`covPathSum_stapleWord_true_sub_smul`,
`covPathSum_stapleWord_false_add_smul`), `‖Ad_P - 1‖ ≤ (R⁴ + 1) ε`, `‖D_+‖ ≤ (1 + R²) r`,
`‖D_-‖ ≤ R² (2 + R²) r`. -/
theorem norm_sum_covPathSum_stapleWord_sub_smul_le (h : LatticeLink X ι → A) (x : X) (μ ν : ι)
    {Ξ : Set X} (hΞ : x ∈ Ξ ∧ x + e μ ∈ Ξ ∧ x + e ν ∈ Ξ ∧ x - e ν ∈ Ξ ∧ x + e μ - e ν ∈ Ξ)
    {R r ε : ℝ} (hR : 1 ≤ R)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hh : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖h l'‖ ≤ r)
    (hS : ∀ b, ‖pathHolonomy e W x (stapleWord μ ν b) • (1 : A) - 1‖ ≤ ε ∧
      ‖(pathHolonomy e W x (stapleWord μ ν b))⁻¹ • (1 : A) - 1‖ ≤ ε) :
    ‖∑ b : Bool, covPathSum e W h x (stapleWord μ ν b) - (covariantSquareCurl e W h x μ ν -
        (ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩))⁻¹ • covariantSquareCurl e W h (x - e ν) μ ν)‖ ≤
      10 * R ^ 8 * ε * r := by
  have hΞ' := hΞ
  obtain ⟨hx, -, hxν, hxν', hxμν⟩ := hΞ
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hh ⟨x, μ⟩ hx)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hS true).1
  have hAd (g : Γ) (h₁ : ‖g • (1 : A)‖ ≤ R) (h₂ : ‖g⁻¹ • (1 : A)‖ ≤ R) (z : A) :
      ‖ConjAct.smulOneHom A g • z‖ ≤ R ^ 2 * ‖z‖ := by
    refine (ConjAct.norm_smulOneHom_smul_le g z).trans ?_
    have := mul_le_mul (mul_le_mul h₁ (le_refl ‖z‖) (norm_nonneg _) hR0) h₂ (norm_nonneg _)
      (mul_nonneg hR0 (norm_nonneg _))
    nlinarith
  have hcost (b : Bool) (z : A) :
      ‖ConjAct.smulOneHom A (pathHolonomy e W x (stapleWord μ ν b)) • z - z‖ ≤
        (R ^ 4 + 1) * ε * ‖z‖ := by
    refine (ConjAct.norm_smulOneHom_smul_sub_le _ z).trans ?_
    have hP := (norm_pathHolonomy_smul_one_le e W x (stapleWord μ ν b) hR0
      fun l hl ↦ hW l (site_mem_of_mem_pathLinks_stapleWord e hΞ' b hl)).2
    have hl4 : (stapleWord μ ν b).length = 4 := by cases b <;> rfl
    rw [hl4] at hP
    have k₁ := mul_le_mul (mul_le_mul (hS b).1 (le_refl ‖z‖) (norm_nonneg _) hε0) hP
      (norm_nonneg _) (mul_nonneg hε0 (norm_nonneg _))
    have k₂ := mul_le_mul_of_nonneg_left (hS b).2 (norm_nonneg z)
    nlinarith
  set Dt := -(h ⟨x, ν⟩ + ConjAct.smulOneHom A (W ⟨x, ν⟩) • h ⟨x + e ν, μ⟩)
  set Df := ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩)⁻¹ • (h ⟨x - e ν, ν⟩ - h ⟨x - e ν, μ⟩ -
    ConjAct.smulOneHom A (W ⟨x - e ν, μ⟩) • h ⟨x + e μ - e ν, ν⟩)
  have ht := covPathSum_stapleWord_true_sub_smul e W h x μ ν
  have hf := covPathSum_stapleWord_false_add_smul e W h x μ ν
  have e₁ : ∑ b : Bool, covPathSum e W h x (stapleWord μ ν b) - (covariantSquareCurl e W h x μ ν -
      (ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩))⁻¹ • covariantSquareCurl e W h (x - e ν) μ ν) =
      (ConjAct.smulOneHom A (pathHolonomy e W x (stapleWord μ ν true)) • Dt - Dt) +
        (ConjAct.smulOneHom A (pathHolonomy e W x (stapleWord μ ν false)) • Df - Df) := by
    rw [Fintype.sum_bool, ← map_inv, ← ht, ← hf]
    abel
  have hDt : ‖Dt‖ ≤ (1 + R ^ 2) * r := by
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    have := hAd _ (hW ⟨x, ν⟩ hx).1 (hW ⟨x, ν⟩ hx).2 (h ⟨x + e ν, μ⟩)
    have := mul_le_mul_of_nonneg_left (hh ⟨x + e ν, μ⟩ hxν) (sq_nonneg R)
    linarith [hh ⟨x, ν⟩ hx]
  have hDf : ‖Df‖ ≤ R ^ 2 * ((2 + R ^ 2) * r) := by
    refine (hAd _ (hW ⟨x - e ν, ν⟩ hxν').2
      (by rw [inv_inv]; exact (hW ⟨x - e ν, ν⟩ hxν').1) _).trans ?_
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (sq_nonneg R)
    have := hAd _ (hW ⟨x - e ν, μ⟩ hxν').1 (hW ⟨x - e ν, μ⟩ hxν').2 (h ⟨x + e μ - e ν, ν⟩)
    have := mul_le_mul_of_nonneg_left (hh ⟨x + e μ - e ν, ν⟩ hxμν) (sq_nonneg R)
    linarith [norm_sub_le (h ⟨x - e ν, ν⟩) (h ⟨x - e ν, μ⟩), hh ⟨x - e ν, ν⟩ hxν',
      hh ⟨x - e ν, μ⟩ hxν']
  rw [e₁]
  refine (norm_add_le _ _).trans ?_
  have k₁ := (hcost true Dt).trans (mul_le_mul_of_nonneg_left hDt (by positivity))
  have k₂ := (hcost false Df).trans (mul_le_mul_of_nonneg_left hDf (by positivity))
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hK : (R ^ 4 + 1) * ((1 + R ^ 2) + R ^ 2 * (2 + R ^ 2)) ≤ 10 * R ^ 8 := by
    have e₂ : R ^ 4 = R ^ 2 * R ^ 2 := by ring
    have e₃ : R ^ 8 = R ^ 2 * R ^ 2 * R ^ 2 * R ^ 2 := by ring
    rw [e₂, e₃]
    nlinarith [mul_le_mul hR2 hR2 zero_le_one (by positivity),
      mul_le_mul (mul_le_mul hR2 hR2 zero_le_one (by positivity)) hR2 zero_le_one
        (by positivity)]
  have k₃ := mul_le_mul_of_nonneg_right hK (mul_nonneg hε0 hr0)
  nlinarith

end StapleGroup

/-! ### The current: the basic estimate and the remainder after the curl-curl -/

section Current

variable [AddCommGroup X] (e : ι → X) [Fintype ι] (proj : A →L[ℂ] A)
  (W : LatticeLink X ι → unitary A)

omit [Fintype ι] in
/-- The staples of a link along its own direction contribute nothing to the current. -/
theorem sum_unitsImPart_stapleWord_self_sub (Z : LatticeLink X ι → A) (x : X) (μ : ι) :
    ∑ b : Bool, (unitsImPart (pathHolonomy e (expField Z * (Unitary.toUnits ∘ W)) x
        (stapleWord μ μ b)) - (ℑ ((pathHolonomy e W x (stapleWord μ μ b) : unitary A) : A) : A) -
        covPathSum e W Z x (stapleWord μ μ b)) = 0 := by
  have hV (b : Bool) : pathHolonomy e (expField Z * (Unitary.toUnits ∘ W)) x (stapleWord μ μ b)
      = 1 := by
    obtain ⟨ht, hf⟩ := pathHolonomy_stapleWord e (expField Z * (Unitary.toUnits ∘ W)) x μ μ
    have h1 (y : X) : squareHolonomy e (expField Z * (Unitary.toUnits ∘ W)) y μ μ = 1 := by
      rw [squareHolonomy]
      group
    cases b
    · rw [hf, h1, inv_one, mul_one, inv_mul_cancel]
    · rw [ht, h1]
  have hI : ℑ (1 : A) = 0 := imaginaryPart_eq_zero_iff.2 (IsSelfAdjoint.one A)
  simp only [hV, unitsImPart_one, pathHolonomy_stapleWord_self, covPathSum_stapleWord_self,
    OneMemClass.coe_one, hI]
  simp

/-- **The basic estimate (1.54) for complex increments** (rs19 §15.6 Steps 2–4): for `Z` at most
`r` on the links with site in `Ξ` (the sites of the staples of `l`), `|ξ|` times its covariant
differences at most `γ` there, and the staple transports of `W` within `ε` of `1`,
`‖𝐉(exp (i Z) W)(l) - J(W)(l) - π ξ⁻³ ∑ h(Z)‖ ≤ |ξ|⁻³ ‖π‖ (d - 1) K`,
`K = (64/3) r³ e^{4r} + (8 r + 16 r² e^{4r}) ε + 2 r γ + 14 r δ + 6 δ²`, `δ = γ + 2 ε r`. The
staples along `l` itself contribute `0`, whence `d - 1`. -/
theorem norm_current_expField_mul_sub_sub_le {ξ : ℝ} (hξ : ξ ≠ 0) (Z : LatticeLink X ι → A)
    (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    {r γ ε : ℝ} (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z l'‖ ≤ r)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      |ξ| * ‖covariantGrad e ξ W Z ν l'‖ ≤ γ)
    (hS : ∀ ν b, ‖((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖current e proj ξ (expField Z * (Unitary.toUnits ∘ W)) l - current e proj ξ W l -
        proj ((ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool, covPathSum e W Z l.site (stapleWord l.dir ν b))‖ ≤
      |ξ ^ 3|⁻¹ * (‖proj‖ * ((Fintype.card ι - 1) *
        (64 / 3 * r ^ 3 * Real.exp (4 * r) + (8 * r + 16 * r ^ 2 * Real.exp (4 * r)) * ε +
          2 * r * γ + 14 * r * (γ + 2 * ε * r) + 6 * (γ + 2 * ε * r) ^ 2))) := by
  classical
  set K := 64 / 3 * r ^ 3 * Real.exp (4 * r) + (8 * r + 16 * r ^ 2 * Real.exp (4 * r)) * ε +
    2 * r * γ + 14 * r * (γ + 2 * ε * r) + 6 * (γ + 2 * ε * r) ^ 2
  have key : current e proj ξ (expField Z * (Unitary.toUnits ∘ W)) l - current e proj ξ W l -
      proj ((ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool, covPathSum e W Z l.site (stapleWord l.dir ν b)) =
      (ξ ^ 3)⁻¹ • ∑ ν, proj (∑ b : Bool, (unitsImPart (pathHolonomy e
        (expField Z * (Unitary.toUnits ∘ W)) l.site (stapleWord l.dir ν b)) -
        (ℑ ((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) : A) -
        covPathSum e W Z l.site (stapleWord l.dir ν b))) := by
    simp only [current, unitsImPart_unitary, ContinuousLinearMap.map_smul_of_tower, map_sum,
      map_sub, Finset.sum_sub_distrib, smul_sub]
  have hK0 : 0 ≤ K := by
    have hr : 0 ≤ r := (norm_nonneg _).trans (hY l (hΞ l.dir).1)
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hS l.dir true)
    have hγ : 0 ≤ γ := (mul_nonneg (abs_nonneg ξ) (norm_nonneg _)).trans (hg l.dir l (hΞ l.dir).1)
    positivity
  have hν (ν : ι) : ‖proj (∑ b : Bool, (unitsImPart (pathHolonomy e
      (expField Z * (Unitary.toUnits ∘ W)) l.site (stapleWord l.dir ν b)) -
      (ℑ ((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) : A) -
      covPathSum e W Z l.site (stapleWord l.dir ν b)))‖ ≤
      if ν = l.dir then 0 else ‖proj‖ * K := by
    split_ifs with hνμ
    · subst hνμ
      rw [sum_unitsImPart_stapleWord_self_sub, map_zero, norm_zero]
    · exact (proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (norm_staplePair_expField_mul_sub_le e W hξ Z l.site l.dir ν (hΞ ν) hY hg (hS ν))
        (norm_nonneg _))
  rw [key, norm_smul, norm_inv, Real.norm_eq_abs]
  gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ ↦ hν ν).trans (le_of_eq ?_))
  have hK (ν : ι) : (if ν = l.dir then (0 : ℝ) else ‖proj‖ * K) =
      ‖proj‖ * K - if ν = l.dir then ‖proj‖ * K else 0 := by split_ifs <;> ring
  simp only [hK, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end Current

section Remainder

variable [AddCommGroup X] (e : ι → X) [Fintype ι] [LinearOrder ι] (proj : A →L[ℂ] A)
  (W : LatticeLink X ι → unitary A)

/-- **The current remainder** (rs19 (J6), [CA]'s `F(U, A)` of (W9)), at a background `W` in a
group `Γ` acting on `A` by left multiplication (unitary or units; `exp (i Z) W` is read in the
units through `g ↦ g • 1`): the holomorphic current of `exp (i Z) W` minus the current of `W` and
the curl-curl `ξ⁻³ D⋆(T Z)` (`curlAdjointCurl`). At a unitary background:
`currentRemainder_unitary`. -/
noncomputable def currentRemainder {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
    (W : LatticeLink X ι → Γ) (ξ : ℝ) (Z : LatticeLink X ι → A) (l : LatticeLink X ι) : A :=
  current e proj ξ (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l -
    current e proj ξ W l - curlAdjointCurl e W ξ Z l

theorem currentRemainder_unitary (ξ : ℝ) (Z : LatticeLink X ι → A) (l : LatticeLink X ι) :
    currentRemainder e proj W ξ Z l = current e proj ξ (expField Z * (Unitary.toUnits ∘ W)) l -
      current e proj ξ W l - curlAdjointCurl e W ξ Z l := by
  rw [currentRemainder, MonoidHom.toHomUnits_smulOneHom_unitary]

/-- **The local current remainder** (rs19 (J19), [CA] I:10362–10515): with the hypotheses of the
basic estimate (`norm_current_expField_mul_sub_sub_le`) and a projection `π` commuting with the
adjoint action and fixing `Z` on `Ξ`, `‖F‖ ≤ |ξ|⁻³ ‖π‖ (d - 1) (K + 10 ε r)`: the basic estimate
plus (J10) (`norm_sum_covPathSum_stapleWord_sub_curlAdjointCurl_le`). -/
theorem norm_currentRemainder_le
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A))
    {ξ : ℝ} (hξ : ξ ≠ 0) (Z : LatticeLink X ι → A) (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Z l') = Z l')
    {r γ ε : ℝ} (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z l'‖ ≤ r)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      |ξ| * ‖covariantGrad e ξ W Z ν l'‖ ≤ γ)
    (hS : ∀ ν b, ‖((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖currentRemainder e proj W ξ Z l‖ ≤
      |ξ ^ 3|⁻¹ * (‖proj‖ * ((Fintype.card ι - 1) *
        (64 / 3 * r ^ 3 * Real.exp (4 * r) + (8 * r + 16 * r ^ 2 * Real.exp (4 * r)) * ε +
          2 * r * γ + 14 * r * (γ + 2 * ε * r) + 6 * (γ + 2 * ε * r) ^ 2 + 10 * ε * r))) := by
  set L := (ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool, covPathSum e W Z l.site (stapleWord l.dir ν b)
  have h₁ := norm_current_expField_mul_sub_sub_le e proj W hξ Z l hΞ hY hg hS
  have h₂ := norm_sum_covPathSum_stapleWord_sub_curlAdjointCurl_le e W ξ Z l hΞ hY hS
  have hc := proj_curlAdjointCurl e W proj hproj ξ Z l hΞ hπ
  have e₁ : currentRemainder e proj W ξ Z l = (current e proj ξ
      (expField Z * (Unitary.toUnits ∘ W)) l - current e proj ξ W l - proj L) +
      proj (L - curlAdjointCurl e W ξ Z l) := by
    rw [currentRemainder_unitary, map_sub, hc]
    abel
  rw [e₁]
  refine (norm_add_le _ _).trans ?_
  have h₃ := (proj.le_opNorm (L - curlAdjointCurl e W ξ Z l)).trans
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  refine (add_le_add h₁ h₃).trans (le_of_eq ?_)
  ring

/-- The polynomial bound behind (J13): at `r = t a`, `γ = t² a`, `ε = c t²` with `0 < t ≤ 1` and
`a, c ∈ [0, 1]`, the constant of `norm_currentRemainder_le` is at most
`t³ (74 + 64 e⁴ / 3) (c + a) a`. -/
theorem currentRemainder_constant_le {t a c : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    64 / 3 * (t * a) ^ 3 * Real.exp (4 * (t * a)) +
        (8 * (t * a) + 16 * (t * a) ^ 2 * Real.exp (4 * (t * a))) * (c * t ^ 2) +
        2 * (t * a) * (t ^ 2 * a) + 14 * (t * a) * (t ^ 2 * a + 2 * (c * t ^ 2) * (t * a)) +
        6 * (t ^ 2 * a + 2 * (c * t ^ 2) * (t * a)) ^ 2 + 10 * (c * t ^ 2) * (t * a) ≤
      t ^ 3 * ((74 + 64 * Real.exp 4 / 3) * ((c + a) * a)) := by
  set E := Real.exp 4
  set X := Real.exp (4 * (t * a))
  have hta : t * a ≤ 1 := by nlinarith
  have hX : X ≤ E := Real.exp_le_exp.2 (by nlinarith)
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have ha2 : a ^ 2 ≤ a := by nlinarith
  have ha3 : a ^ 3 ≤ a ^ 2 := by nlinarith
  have hct : c * t ≤ 1 := by nlinarith
  have f1 : (t * a) ^ 3 * X ≤ t ^ 3 * (a ^ 2 * E) := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ha3 hX hX0 (sq_nonneg a)) ht3
  have f2 : (t * a) ^ 2 * X * (c * t ^ 2) ≤ t ^ 3 * (c * a * E) := by
    have h1 : t * (a ^ 2 * X) ≤ 1 * (a * E) :=
      mul_le_mul ht1 (mul_le_mul ha2 hX hX0 ha0) (by positivity) zero_le_one
    have h2 : (t * a) ^ 2 * X * (c * t ^ 2) = t ^ 3 * c * (t * (a ^ 2 * X)) := by ring
    rw [h2]
    have h3 : t ^ 3 * c * (t * (a ^ 2 * X)) ≤ t ^ 3 * c * (1 * (a * E)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have f3 : (t * a) ^ 2 * (c * t ^ 2) ≤ t ^ 3 * (c * a) := by
    have h1 : t * a ^ 2 ≤ 1 * a := mul_le_mul ht1 ha2 (sq_nonneg a) zero_le_one
    have h2 : (t * a) ^ 2 * (c * t ^ 2) = t ^ 3 * c * (t * a ^ 2) := by ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ t ^ 3 * c)
    linarith
  have f4 : (t ^ 2 * a + 2 * (c * t ^ 2) * (t * a)) ^ 2 ≤ t ^ 3 * (9 * a ^ 2) := by
    have h1 : (t ^ 2 * a + 2 * (c * t ^ 2) * (t * a)) ^ 2 =
        t ^ 3 * (t * (a ^ 2 * (1 + 2 * (c * t)) ^ 2)) := by ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ ht3
    have h2 : (1 + 2 * (c * t)) ^ 2 ≤ 9 := by nlinarith [mul_nonneg hc0 ht.le]
    have h3 : a ^ 2 * (1 + 2 * (c * t)) ^ 2 ≤ a ^ 2 * 9 :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
    nlinarith [mul_nonneg ht.le (sq_nonneg a)]
  have hca : 0 ≤ c * a := mul_nonneg hc0 ha0
  have hcaE : 0 ≤ t ^ 3 * (c * a * E) := by positivity
  have ha2' : 0 ≤ t ^ 3 * a ^ 2 := by positivity
  nlinarith [f1, f2, f3, f4, hcaE, ha2', mul_nonneg ht3 hca]

/-- **(J13)**, the scale-uniform local current remainder (rs19 §15.6, [CA] I:10362–10515): for an
increment `Z = η A` with `ℓ ‖A‖ ≤ a` and `ℓ² ‖∇A‖ ≤ a` on the staples of `l` (in the carrier's
units: `‖Z‖ ≤ (η/ℓ) a`, `η ‖∇^η Z‖ ≤ (η/ℓ)² a`), staple transports of `W` within `c (η/ℓ)²` of
`1`, `0 < η ≤ ℓ`, `a, c ∈ [0, 1]`, and `π` as in `norm_currentRemainder_le`,
`ℓ³ ‖F(W, Z)(l)‖ ≤ C_F (c + a) a`, `C_F = n_d (37 + 32 e⁴ / 3)`, `n_d = 2 (d - 1) ‖π‖`. -/
theorem norm_currentRemainder_le_scaled
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A))
    {η ℓ : ℝ} (hη : 0 < η) (hηℓ : η ≤ ℓ) (Z : LatticeLink X ι → A) (l : LatticeLink X ι)
    {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Z l') = Z l')
    {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z l'‖ ≤ η / ℓ * a)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * ‖covariantGrad e η W Z ν l'‖ ≤ (η / ℓ) ^ 2 * a)
    (hS : ∀ ν b, ‖((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤
      c * (η / ℓ) ^ 2) :
    ℓ ^ 3 * ‖currentRemainder e proj W η Z l‖ ≤
      2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3) * ((c + a) * a) := by
  set t := η / ℓ with htdef
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  have ht : 0 < t := div_pos hη hℓ
  have ht1 : t ≤ 1 := (div_le_one hℓ).2 hηℓ
  have hd : (0 : ℝ) ≤ Fintype.card ι - 1 := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨l.dir⟩
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast this
    linarith
  have h := norm_currentRemainder_le e proj W hproj hη.ne' Z l hΞ hπ (r := t * a)
    (γ := t ^ 2 * a) (ε := c * t ^ 2) hY (fun ν l' hl' ↦ by rw [abs_of_pos hη]; exact hg ν l' hl')
    hS
  have hK := currentRemainder_constant_le ht ht1 ha0 ha1 hc0 hc1
  have hℓt : ℓ ^ 3 * |η ^ 3|⁻¹ = (t ^ 3)⁻¹ := by
    rw [abs_of_pos (pow_pos hη 3), htdef, div_pow, inv_div]
    field_simp
  have hπd : 0 ≤ ‖proj‖ * (Fintype.card ι - 1) := mul_nonneg (norm_nonneg _) hd
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hℓ.le 3)).trans ?_
  rw [← mul_assoc, hℓt]
  have h3 := mul_le_mul_of_nonneg_left hK (mul_nonneg (inv_nonneg.2 (pow_nonneg ht.le 3)) hπd)
  have e3 : (t ^ 3)⁻¹ * (‖proj‖ * (Fintype.card ι - 1)) *
      (t ^ 3 * ((74 + 64 * Real.exp 4 / 3) * ((c + a) * a))) =
      2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3) * ((c + a) * a) := by
    field_simp
    ring
  rw [e3] at h3
  refine le_trans (le_of_eq ?_) h3
  ring

end Remainder

/-! ### The current remainder at a background group: (R4-38), (R4-40) -/

section RemainderGroup

variable [AddCommGroup X] (e : ι → X) [Fintype ι] [LinearOrder ι] (proj : A →L[ℂ] A)
  {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ)

omit [Fintype ι] [LinearOrder ι] in
/-- The covariant differences are real-linear in the field. -/
theorem covariantGrad_smul_field (ξ c : ℝ) (Y : LatticeLink X ι → A) (ν : ι)
    (l : LatticeLink X ι) : covariantGrad e ξ W (c • Y) ν l = c • covariantGrad e ξ W Y ν l := by
  simp only [covariantGrad_apply_smul, Pi.smul_apply, smul_comm (ConjAct.smulOneHom A _) c,
    ← smul_sub, smul_comm ξ⁻¹ c]

omit [Fintype ι] [LinearOrder ι] in
/-- The covariant differences of a difference of fields. -/
theorem covariantGrad_sub_field (ξ : ℝ) (Y₁ Y₂ : LatticeLink X ι → A) (ν : ι)
    (l : LatticeLink X ι) : covariantGrad e ξ W (Y₂ - Y₁) ν l =
      covariantGrad e ξ W Y₂ ν l - covariantGrad e ξ W Y₁ ν l := by
  simp only [covariantGrad_apply_smul, Pi.sub_apply, smul_sub]
  abel

omit [LinearOrder ι] in
/-- **The basic estimate (1.54) at a background group** (rs19 §31.1): with `‖W^{±1} • 1‖ ≤ R`,
`1 ≤ R`, on the links with site in `Ξ` (the sites of the staples of `l`), the staple transports
of `W` and their inverses within `ε` of `1`, `Z` at most `r` and `|ξ|` times its covariant
differences at most `γ` there, `‖𝐉(exp (i Z) W)(l) - 𝐉(W)(l) - π ξ⁻³ ∑ h(Z)‖ ≤
|ξ|⁻³ ‖π‖ (d - 1) R²⁰ ((64/3) r³ e^{4r} + 8 ε r + 34 ε r² + 14 r γ)`: one
`norm_staplePair_expField_mul_smul_sub_le` per plane, the staples along `l` contributing `0`. -/
theorem norm_current_expField_mul_smul_sub_sub_le {ξ : ℝ} (hξ : ξ ≠ 0) (Z : LatticeLink X ι → A)
    (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    {R r γ ε : ℝ} (hR : 1 ≤ R)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z l'‖ ≤ r)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      |ξ| * ‖covariantGrad e ξ W Z ν l'‖ ≤ γ)
    (hS : ∀ ν b, ‖pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) - 1‖ ≤ ε ∧
      ‖(pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) - 1‖ ≤ ε) :
    ‖current e proj ξ (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l -
        current e proj ξ W l -
        proj ((ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool, covPathSum e W Z l.site (stapleWord l.dir ν b))‖ ≤
      |ξ ^ 3|⁻¹ * (‖proj‖ * ((Fintype.card ι - 1) * (R ^ 20 *
        (64 / 3 * r ^ 3 * Real.exp (4 * r) + 8 * ε * r + 34 * ε * r ^ 2 + 14 * r * γ)))) := by
  classical
  set K := R ^ 20 * (64 / 3 * r ^ 3 * Real.exp (4 * r) + 8 * ε * r + 34 * ε * r ^ 2 + 14 * r * γ)
  have key : current e proj ξ (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l -
      current e proj ξ W l -
      proj ((ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool, covPathSum e W Z l.site (stapleWord l.dir ν b)) =
      (ξ ^ 3)⁻¹ • ∑ ν, proj (∑ b : Bool, (unitsImPart (pathHolonomy e
        (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l.site
          (stapleWord l.dir ν b)) -
        unitsImPart (A := A) (pathHolonomy e W l.site (stapleWord l.dir ν b)) -
        covPathSum e W Z l.site (stapleWord l.dir ν b))) := by
    simp only [current, ContinuousLinearMap.map_smul_of_tower, map_sum, map_sub,
      Finset.sum_sub_distrib, smul_sub]
  have hK0 : 0 ≤ K := by
    have hr : 0 ≤ r := (norm_nonneg _).trans (hY l (hΞ l.dir).1)
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hS l.dir true).1
    have hγ : 0 ≤ γ := (mul_nonneg (abs_nonneg ξ) (norm_nonneg _)).trans (hg l.dir l (hΞ l.dir).1)
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    positivity
  have hν (ν : ι) : ‖proj (∑ b : Bool, (unitsImPart (pathHolonomy e
      (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l.site
        (stapleWord l.dir ν b)) -
      unitsImPart (A := A) (pathHolonomy e W l.site (stapleWord l.dir ν b)) -
      covPathSum e W Z l.site (stapleWord l.dir ν b)))‖ ≤
      if ν = l.dir then 0 else ‖proj‖ * K := by
    split_ifs with hνμ
    · subst hνμ
      rw [sum_unitsImPart_stapleWord_self_sub_smul, map_zero, norm_zero]
    · exact (proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (norm_staplePair_expField_mul_smul_sub_le e W hξ Z l.site l.dir ν (hΞ ν) hR hW hY hg
          (hS ν)) (norm_nonneg _))
  rw [key, norm_smul, norm_inv, Real.norm_eq_abs]
  gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ ↦ hν ν).trans (le_of_eq ?_))
  have hK (ν : ι) : (if ν = l.dir then (0 : ℝ) else ‖proj‖ * K) =
      ‖proj‖ * K - if ν = l.dir then ‖proj‖ * K else 0 := by split_ifs <;> ring
  simp only [hK, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **(J10) at a background group** (rs19 §31.1): with the hypotheses of
`norm_sum_covPathSum_stapleWord_sub_smul_le` on the staples of `l` and `h` at most `r` there,
`‖ξ⁻³ ∑ h_w(h) - ξ⁻³ D⋆(T h)‖ ≤ |ξ|⁻³ (d - 1) 10 R⁸ ε r`; the staples along `l` contribute `0`. -/
theorem norm_sum_covPathSum_stapleWord_sub_curlAdjointCurl_smul_le (ξ : ℝ)
    (h : LatticeLink X ι → A) (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    {R r ε : ℝ} (hR : 1 ≤ R)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hh : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖h l'‖ ≤ r)
    (hS : ∀ ν b, ‖pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) - 1‖ ≤ ε ∧
      ‖(pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) - 1‖ ≤ ε) :
    ‖(ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool, covPathSum e W h l.site (stapleWord l.dir ν b) -
        curlAdjointCurl e W ξ h l‖ ≤ |ξ ^ 3|⁻¹ * ((Fintype.card ι - 1) * (10 * R ^ 8 * ε * r)) := by
  classical
  have hν (ν : ι) : ‖∑ b : Bool, covPathSum e W h l.site (stapleWord l.dir ν b) -
      (covariantSquareCurl e W h l.site l.dir ν - (ConjAct.smulOneHom A (W ⟨l.site - e ν, ν⟩))⁻¹ •
        covariantSquareCurl e W h (l.site - e ν) l.dir ν)‖ ≤
      if ν = l.dir then 0 else 10 * R ^ 8 * ε * r := by
    split_ifs with hνμ
    · subst hνμ
      simp [covPathSum_stapleWord_self_smul]
    · exact norm_sum_covPathSum_stapleWord_sub_smul_le e W h l.site l.dir ν (hΞ ν) hR hW hh (hS ν)
  rw [curlAdjointCurl_eq_smul, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv,
    Real.norm_eq_abs]
  gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ ↦ hν ν).trans (le_of_eq ?_))
  have hK (ν : ι) : (if ν = l.dir then (0 : ℝ) else 10 * R ^ 8 * ε * r) =
      10 * R ^ 8 * ε * r - if ν = l.dir then 10 * R ^ 8 * ε * r else 0 := by
    split_ifs <;> ring
  simp only [hK, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **The local current remainder at a background group** (rs19 §31.1, (R4-38) in the units of
the increment `Z`): with `‖W^{±1} • 1‖ ≤ R`, `1 ≤ R`, on the links with site in `Ξ` (the sites of
the staples of `l`), the staple transports of `W` and their inverses within `ε` of `1`, `Z` at
most `r` and `|ξ|` times its covariant differences at most `γ` there, and a projection `π`
commuting with the adjoint action of `Γ` and fixing `Z` on `Ξ`,
`‖F(W, Z)(l)‖ ≤ |ξ|⁻³ ‖π‖ (d - 1) R²⁰ ((64/3) r³ e^{4r} + 18 ε r + 34 ε r² + 14 r γ)`: the basic
estimate `norm_current_expField_mul_smul_sub_sub_le` plus (J10)
(`norm_sum_covPathSum_stapleWord_sub_curlAdjointCurl_smul_le`, `10 R⁸ ≤ 10 R²⁰`). -/
theorem norm_currentRemainder_smul_le
    (hproj : ∀ (g : Γ) (a : A),
      proj (ConjAct.smulOneHom A g • a) = ConjAct.smulOneHom A g • proj a)
    {ξ : ℝ} (hξ : ξ ≠ 0) (Z : LatticeLink X ι → A) (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Z l') = Z l')
    {R r γ ε : ℝ} (hR : 1 ≤ R)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z l'‖ ≤ r)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      |ξ| * ‖covariantGrad e ξ W Z ν l'‖ ≤ γ)
    (hS : ∀ ν b, ‖pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) - 1‖ ≤ ε ∧
      ‖(pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) - 1‖ ≤ ε) :
    ‖currentRemainder e proj W ξ Z l‖ ≤
      |ξ ^ 3|⁻¹ * (‖proj‖ * ((Fintype.card ι - 1) * (R ^ 20 *
        (64 / 3 * r ^ 3 * Real.exp (4 * r) + 18 * ε * r + 34 * ε * r ^ 2 + 14 * r * γ)))) := by
  set L := (ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool, covPathSum e W Z l.site (stapleWord l.dir ν b)
  have h₁ := norm_current_expField_mul_smul_sub_sub_le e proj W hξ Z l hΞ hR hW hY hg hS
  have h₂ := norm_sum_covPathSum_stapleWord_sub_curlAdjointCurl_smul_le e W ξ Z l hΞ hR hW hY hS
  have hc := proj_curlAdjointCurl_smul e W proj hproj ξ Z l hΞ hπ
  have e₁ : currentRemainder e proj W ξ Z l = (current e proj ξ
      (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l -
        current e proj ξ W l - proj L) + proj (L - curlAdjointCurl e W ξ Z l) := by
    rw [currentRemainder, map_sub, hc]
    abel
  rw [e₁]
  refine (norm_add_le _ _).trans ?_
  have h₃ := (proj.le_opNorm (L - curlAdjointCurl e W ξ Z l)).trans
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  refine (add_le_add h₁ h₃).trans ?_
  have hd : (0 : ℝ) ≤ Fintype.card ι - 1 := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
    linarith
  have hr : 0 ≤ r := (norm_nonneg _).trans (hY l (hΞ l.dir).1)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hS l.dir true).1
  have hq : 0 ≤ |ξ ^ 3|⁻¹ * ‖proj‖ * (Fintype.card ι - 1) := by positivity
  have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hR (by norm_num : 8 ≤ 20)) (by positivity : (0 : ℝ) ≤ 10 * ε * r)) hq
  nlinarith [k]

/-- **(R4-38)**, the local current remainder at a complex background (rs19 §31.1): for the
increment `η Y` at spacing `η > 0` with `‖Y‖ ≤ h` and `‖∇_W Y‖ ≤ g` on the links with site in `Ξ`
(the sites of the staples of `l`), `‖W^{±1} • 1‖ ≤ R`, `1 ≤ R`, there, the staple transports of `W`
and their inverses within `ε` of `1`, and a projection `π` commuting with the adjoint action of
`Γ` and fixing `Y` on `Ξ`, `‖F(W, Y)(l)‖ ≤ n_d R²⁰ [10 ε η⁻² h + 7 h g + 20 ε η⁻¹ h² +
(32/3) e^{4 η h} h³]`, `n_d = 2 (d - 1) ‖π‖`: [CA]'s `F(U, A)` of (W9) is
`currentRemainder e proj W η (η • A)`. Neither `W` unitary nor `Y` self-adjoint.
At a unitary background (`R = 1`) this and the (J19) bound `norm_currentRemainder_le` do not
compare: per plane, in the units `r = η h`, `γ = η² g`, (J19) is `(64/3) r³ e^{4r} + 18 ε r +
16 r γ + 28 ε r² + 16 ε r² e^{4r} + 6 (γ + 2 ε r)²` and this is
`(64/3) r³ e^{4r} + 20 ε r + 14 r γ + 40 ε r²`. -/
theorem norm_currentRemainder_smul_le_spacing
    (hproj : ∀ (g : Γ) (a : A),
      proj (ConjAct.smulOneHom A g • a) = ConjAct.smulOneHom A g • proj a)
    {η : ℝ} (hη : 0 < η) (Y : LatticeLink X ι → A) (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Y l') = Y l')
    {R h g ε : ℝ} (hR : 1 ≤ R)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hh : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Y l'‖ ≤ h)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ → ‖covariantGrad e η W Y ν l'‖ ≤ g)
    (hS : ∀ ν b, ‖pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) - 1‖ ≤ ε ∧
      ‖(pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) - 1‖ ≤ ε) :
    ‖currentRemainder e proj W η (η • Y) l‖ ≤ 2 * (Fintype.card ι - 1) * ‖proj‖ * R ^ 20 *
      (10 * ε / η ^ 2 * h + 7 * h * g + 20 * ε / η * h ^ 2 +
        32 / 3 * Real.exp (4 * η * h) * h ^ 3) := by
  have hZ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖(η • Y) l'‖ ≤ η * h := fun l' hl' ↦ by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left (hh l' hl') hη.le
  have hgZ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      |η| * ‖covariantGrad e η W (η • Y) ν l'‖ ≤ η ^ 2 * g := fun ν l' hl' ↦ by
    rw [covariantGrad_smul_field, norm_smul, Real.norm_of_nonneg hη.le, abs_of_pos hη,
      ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (hg ν l' hl') (by positivity)
  have hπZ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj ((η • Y) l') = (η • Y) l' :=
    fun l' hl' ↦ by rw [Pi.smul_apply, ContinuousLinearMap.map_smul_of_tower, hπ l' hl']
  have H := norm_currentRemainder_smul_le e proj W hproj hη.ne' (η • Y) l hΞ hπZ hR hW hZ hgZ hS
  rw [abs_of_pos (pow_pos hη 3), ← mul_assoc 4 η h] at H
  refine H.trans (le_of_eq_of_le (b := ‖proj‖ * (Fintype.card ι - 1) * R ^ 20 *
    (64 / 3 * (Real.exp (4 * η * h) * h ^ 3) + 18 * (ε / η ^ 2 * h) + 34 * (ε / η * h ^ 2) +
      14 * (h * g))) (by field_simp) ?_)
  have hd : (0 : ℝ) ≤ Fintype.card ι - 1 := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
    linarith
  have hh0 : 0 ≤ h := (norm_nonneg _).trans (hh l (hΞ l.dir).1)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hS l.dir true).1
  have e₃ : 2 * (Fintype.card ι - 1) * ‖proj‖ * R ^ 20 * (10 * ε / η ^ 2 * h + 7 * h * g +
      20 * ε / η * h ^ 2 + 32 / 3 * Real.exp (4 * η * h) * h ^ 3) =
      ‖proj‖ * (Fintype.card ι - 1) * R ^ 20 * (2 * (10 * (ε / η ^ 2 * h) + 7 * (h * g) +
        20 * (ε / η * h ^ 2) + 32 / 3 * (Real.exp (4 * η * h) * h ^ 3))) := by ring
  rw [e₃]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : 0 ≤ ε / η ^ 2 * h := by positivity
  have : 0 ≤ ε / η * h ^ 2 := by positivity
  linarith

/-- **(R4-40)** (rs19 §31.2), the scaled local current remainder at a complex background, in the
C*-norm: for the increment `η Y`, `0 < η ≤ ℓ`, with `ℓ ‖Y‖ ≤ a` and `ℓ² ‖∇_W Y‖ ≤ a` on the
staples of `l`, `a ≤ 1`, `‖W^{±1} • 1‖ ≤ R`, `1 ≤ R`, there, the staple transports of `W` and
their inverses within `c (η/ℓ)²` of `1`, and `π` as in (R4-38),
`ℓ³ ‖F(W, Y)(l)‖ ≤ R²⁰ C_F (c + a) a`, `C_F = n_d (37 + 32 e⁴ / 3)`: (R4-38) at `h = a / ℓ`,
`g = a / ℓ²`, `ε = c (η/ℓ)²`. `C_F` is the constant of (J13) (`norm_currentRemainder_le_scaled`).
rs19 states (R4-40) in the normalised Hilbert–Schmidt norm, with `C_{d,n}` of (R3-1) (`h, g, ε`
times `√n`); see **Norms** in the module docstring. -/
theorem norm_currentRemainder_smul_le_scaled
    (hproj : ∀ (g : Γ) (a : A),
      proj (ConjAct.smulOneHom A g • a) = ConjAct.smulOneHom A g • proj a)
    {η ℓ : ℝ} (hη : 0 < η) (hηℓ : η ≤ ℓ) (Y : LatticeLink X ι → A) (l : LatticeLink X ι)
    {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Y l') = Y l')
    {R a c : ℝ} (hR : 1 ≤ R) (ha1 : a ≤ 1)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hh : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖Y l'‖ ≤ a)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W Y ν l'‖ ≤ a)
    (hS : ∀ ν b, ‖pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) - 1‖ ≤
        c * (η / ℓ) ^ 2 ∧
      ‖(pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) - 1‖ ≤ c * (η / ℓ) ^ 2) :
    ℓ ^ 3 * ‖currentRemainder e proj W η (η • Y) l‖ ≤
      R ^ 20 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3)) *
        ((c + a) * a) := by
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  set t := η / ℓ with htdef
  have ht : 0 < t := div_pos hη hℓ
  have ht1 : t ≤ 1 := (div_le_one hℓ).2 hηℓ
  have ha0 : 0 ≤ a := (mul_nonneg hℓ.le (norm_nonneg _)).trans (hh l (hΞ l.dir).1)
  have hc0 : 0 ≤ c := by
    have h0 := (norm_nonneg _).trans (hS l.dir true).1
    exact le_of_mul_le_mul_right (by simpa using h0) (by positivity : 0 < t ^ 2)
  have hd : (0 : ℝ) ≤ Fintype.card ι - 1 := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
    linarith
  have H := norm_currentRemainder_smul_le_spacing e proj W hproj hη Y l hΞ hπ (h := a / ℓ)
    (g := a / ℓ ^ 2) (ε := c * t ^ 2) hR hW
    (fun l' hl' ↦ by rw [le_div_iff₀ hℓ, mul_comm]; exact hh l' hl')
    (fun ν l' hl' ↦ by rw [le_div_iff₀ (by positivity), mul_comm]; exact hg ν l' hl') hS
  have e₂ : 4 * η * (a / ℓ) = 4 * t * a := by rw [htdef]; ring
  rw [e₂] at H
  refine (mul_le_mul_of_nonneg_left H (by positivity)).trans (le_of_eq_of_le
    (b := 2 * (Fintype.card ι - 1) * ‖proj‖ * R ^ 20 * (10 * c * a + 7 * a ^ 2 +
      20 * c * t * a ^ 2 + 32 / 3 * Real.exp (4 * t * a) * a ^ 3)) ?_ ?_)
  · rw [htdef]
    field_simp
  have hX : Real.exp (4 * t * a) ≤ Real.exp 4 :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul ht1 ha1 ha0 zero_le_one])
  have ha2 : a ^ 2 ≤ a := by nlinarith
  have ha3 : a ^ 3 ≤ (c + a) * a := by nlinarith
  have f1 : Real.exp (4 * t * a) * a ^ 3 ≤ Real.exp 4 * ((c + a) * a) :=
    mul_le_mul hX ha3 (by positivity) (Real.exp_pos _).le
  have f2 : c * t * a ^ 2 ≤ (c + a) * a := by
    nlinarith [mul_le_mul ht1 ha2 (sq_nonneg a) zero_le_one, mul_nonneg hc0 ht.le]
  have hP : 10 * c * a + 7 * a ^ 2 + 20 * c * t * a ^ 2 + 32 / 3 * Real.exp (4 * t * a) * a ^ 3 ≤
      (37 + 32 * Real.exp 4 / 3) * ((c + a) * a) := by nlinarith [mul_nonneg hc0 ha0]
  have hq : 0 ≤ 2 * (Fintype.card ι - 1) * ‖proj‖ * R ^ 20 := by positivity
  have := mul_le_mul_of_nonneg_left hP hq
  linarith

end RemainderGroup

/-! ### Analyticity of the remainder in the increment -/

section Analytic

variable [AddCommGroup X] [Fintype X] [Fintype ι] (e : ι → X) {Γ : Type*} [Group Γ]
  [MulAction Γ A] [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ)

omit [AddCommGroup X] in
theorem analyticAt_smulOneHom_smul_comp {f : (LatticeLink X ι → A) → A}
    {Z₀ : LatticeLink X ι → A} (g : Γ) (hf : AnalyticAt ℂ f Z₀) :
    AnalyticAt ℂ (fun Z ↦ ConjAct.smulOneHom A g • f Z) Z₀ := by
  simp only [ConjAct.smulOneHom_smul]
  exact (analyticAt_const.mul hf).mul analyticAt_const

variable [LinearOrder ι] (proj : A →L[ℂ] A)

/-- **The curl-curl is analytic in the increment** (it is linear), at a background in `Γ`. -/
theorem analyticAt_curlAdjointCurl (ξ : ℝ) (l : LatticeLink X ι) (Z₀ : LatticeLink X ι → A) :
    AnalyticAt ℂ (fun Z ↦ curlAdjointCurl e W ξ Z l) Z₀ := by
  have hsq (x : X) (μ ν : ι) : AnalyticAt ℂ (fun Z ↦ covariantSquareCurl e W Z x μ ν) Z₀ := by
    simp only [covariantSquareCurl_apply_smul]
    exact (((analyticAt_apply_link _ Z₀).add (analyticAt_smulOneHom_smul_comp _
      (analyticAt_apply_link _ Z₀))).sub (analyticAt_smulOneHom_smul_comp _
        (analyticAt_apply_link _ Z₀))).sub (analyticAt_apply_link _ Z₀)
  simp only [curlAdjointCurl_eq_smul, ← map_inv]
  exact AnalyticAt.fun_const_smul (Finset.analyticAt_fun_sum _ fun ν _ ↦
    (hsq _ _ _).sub (analyticAt_smulOneHom_smul_comp _ (hsq _ _ _)))

/-- **The current remainder is analytic in the increment**, at a background in `Γ`. -/
theorem analyticAt_currentRemainder (ξ : ℝ) (l : LatticeLink X ι) (Z₀ : LatticeLink X ι → A) :
    AnalyticAt ℂ (fun Z ↦ currentRemainder e proj W ξ Z l) Z₀ := by
  simp only [currentRemainder]
  exact ((analyticAt_current_expField_mul e proj ξ W l Z₀).sub analyticAt_const).sub
    (analyticAt_curlAdjointCurl e W ξ l Z₀)

end Analytic

/-! ### (J14): the Lipschitz bound -/

section Lipschitz

/-- A point `x₁ + w (x₂ - x₁)` at distance `R` from a point of the segment `[x₁, x₂]`. -/
theorem norm_add_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x₁ x₂ : E)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {w : ℂ} {m b R : ℝ} (h₁ : ‖x₁‖ ≤ m) (h₂ : ‖x₂‖ ≤ m)
    (hb : ‖x₂ - x₁‖ ≤ b) (hw : ‖w - s‖ = R) :
    ‖x₁ + w • (x₂ - x₁)‖ ≤ m + R * b := by
  have e₁ : x₁ + w • (x₂ - x₁) =
      ((1 - s : ℝ) : ℂ) • x₁ + (s : ℂ) • x₂ + (w - s) • (x₂ - x₁) := by
    push_cast
    module
  rw [e₁]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_smul, norm_smul, norm_smul, hw, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
  have k₁ := mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ 1 - s)
  have k₂ := mul_le_mul_of_nonneg_left h₂ hs0
  have hR : 0 ≤ R := hw ▸ norm_nonneg _
  have k₃ := mul_le_mul_of_nonneg_left hb hR
  nlinarith

variable [AddCommGroup X] (e : ι → X)

theorem covariantGrad_add_smul_sub (ξ : ℝ) {Γ : Type*} [Group Γ] [MulAction Γ A]
    [IsScalarTower Γ A A] (U : LatticeLink X ι → Γ) (Y₁ Y₂ : LatticeLink X ι → A) (w : ℂ) (ν : ι)
    (l : LatticeLink X ι) :
    covariantGrad e ξ U (Y₁ + w • (Y₂ - Y₁)) ν l = covariantGrad e ξ U Y₁ ν l +
      w • (covariantGrad e ξ U Y₂ ν l - covariantGrad e ξ U Y₁ ν l) := by
  simp only [covariantGrad_apply_smul, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_add,
    smul_sub, smul_comm (ConjAct.smulOneHom A (U ⟨l.site, ν⟩)) w]
  generalize ConjAct.smulOneHom A (U ⟨l.site, ν⟩) • Y₁ ⟨l.site + e ν, l.dir⟩ = p₁
  generalize ConjAct.smulOneHom A (U ⟨l.site, ν⟩) • Y₂ ⟨l.site + e ν, l.dir⟩ = p₂
  simp only [← Complex.coe_smul]
  module

theorem le_zero_of_forall_le_div {x K : ℝ} (hK : 0 ≤ K) (h : ∀ R : ℝ, 0 < R → x ≤ K / R) :
    x ≤ 0 := by
  by_contra hx
  push Not at hx
  have h1 := h ((K + 1) / x) (by positivity)
  rw [div_div_eq_mul_div] at h1
  have h2 : K * x / (K + 1) < x := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end Lipschitz

section LipschitzRemainder

variable [AddCommGroup X] [Finite X] [Fintype ι] [LinearOrder ι] (e : ι → X)
  (proj : A →L[ℂ] A) (W : LatticeLink X ι → unitary A)

/-- **The Cauchy step of (J14)**: for increments `Z₁, Z₂` with the bounds of (J13) at amplitude
`a₀`, difference at amplitude `b` (the norm `‖A₂ - A₁‖_ℓ` of rs19), `2 a₀ + c ≤ 1` and any
`R > 0` with `R b ≤ a₀ + c`, `ℓ³ ‖F(Z₂) - F(Z₁)‖ ≤ C_F (2 a₀ + 2 c) (2 a₀ + c) / R`: the circles of
radius `R` about the segment stay in the ball of amplitude `2 a₀ + c` of (J13). -/
theorem norm_currentRemainder_sub_le_div
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A))
    {η ℓ : ℝ} (hη : 0 < η) (hηℓ : η ≤ ℓ) (Z₁ Z₂ : LatticeLink X ι → A) (l : LatticeLink X ι)
    {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Z₁ l') = Z₁ l')
    (hπ₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Z₂ l') = Z₂ l')
    {a₀ b c R : ℝ} (ha₀ : 0 ≤ a₀) (hc0 : 0 ≤ c) (h2 : 2 * a₀ + c ≤ 1) (hR : 0 < R)
    (hRb : R * b ≤ a₀ + c)
    (hY₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z₁ l'‖ ≤ η / ℓ * a₀)
    (hY₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z₂ l'‖ ≤ η / ℓ * a₀)
    (hg₁ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * ‖covariantGrad e η W Z₁ ν l'‖ ≤ (η / ℓ) ^ 2 * a₀)
    (hg₂ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * ‖covariantGrad e η W Z₂ ν l'‖ ≤ (η / ℓ) ^ 2 * a₀)
    (hYd : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z₂ l' - Z₁ l'‖ ≤ η / ℓ * b)
    (hgd : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * ‖covariantGrad e η W Z₂ ν l' - covariantGrad e η W Z₁ ν l'‖ ≤ (η / ℓ) ^ 2 * b)
    (hS : ∀ ν b, ‖((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤
      c * (η / ℓ) ^ 2) :
    ℓ ^ 3 * ‖currentRemainder e proj W η Z₂ l - currentRemainder e proj W η Z₁ l‖ ≤
      2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3) *
        ((c + (2 * a₀ + c)) * (2 * a₀ + c)) / R := by
  have := Fintype.ofFinite X
  set K := 2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3)
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  have hηℓ' : 0 < η / ℓ := div_pos hη hℓ
  have hb : 0 ≤ b := by
    have h := (norm_nonneg _).trans (hYd l (hΞ l.dir).1)
    exact nonneg_of_mul_nonneg_right (by linarith) hηℓ'
  set ψ : ℂ → A := fun w ↦ currentRemainder e proj W η (Z₁ + w • (Z₂ - Z₁)) l
  have hψd : Differentiable ℂ ψ := fun w ↦
    (analyticAt_currentRemainder e W proj η l _).differentiableAt.comp w
      ((differentiableAt_const _).add (differentiableAt_id.smul_const (Z₂ - Z₁)))
  have hψ1 : ψ 1 = currentRemainder e proj W η Z₂ l := by simp [ψ]
  have hψ0 : ψ 0 = currentRemainder e proj W η Z₁ l := by simp [ψ]
  have hK : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ w ∈ Metric.sphere (s : ℂ) R,
      ‖ψ w‖ ≤ K * ((c + (2 * a₀ + c)) * (2 * a₀ + c)) / ℓ ^ 3 := by
    intro s hs0 hs1 w hw
    rw [mem_sphere_iff_norm] at hw
    have haR0 : 0 ≤ a₀ + R * b := by positivity
    have haR1 : a₀ + R * b ≤ 2 * a₀ + c := by linarith
    have hP : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
        ‖(Z₁ + w • (Z₂ - Z₁)) l'‖ ≤ η / ℓ * (a₀ + R * b) := fun l' hl' ↦ by
      have h := norm_add_smul_sub_le (Z₁ l') (Z₂ l') hs0 hs1 (hY₁ l' hl') (hY₂ l' hl')
        (hYd l' hl') hw
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
      exact h.trans (le_of_eq (by ring))
    have hgP : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
        η * ‖covariantGrad e η W (Z₁ + w • (Z₂ - Z₁)) ν l'‖ ≤ (η / ℓ) ^ 2 * (a₀ + R * b) := by
      intro ν l' hl'
      rw [covariantGrad_add_smul_sub]
      have k₁ : ‖covariantGrad e η W Z₁ ν l'‖ ≤ (η / ℓ) ^ 2 * a₀ / η := by
        rw [le_div_iff₀ hη, mul_comm]; exact hg₁ ν l' hl'
      have k₂ : ‖covariantGrad e η W Z₂ ν l'‖ ≤ (η / ℓ) ^ 2 * a₀ / η := by
        rw [le_div_iff₀ hη, mul_comm]; exact hg₂ ν l' hl'
      have k₃ : ‖covariantGrad e η W Z₂ ν l' - covariantGrad e η W Z₁ ν l'‖ ≤
          (η / ℓ) ^ 2 * b / η := by
        rw [le_div_iff₀ hη, mul_comm]; exact hgd ν l' hl'
      have h := norm_add_smul_sub_le _ _ hs0 hs1 k₁ k₂ k₃ hw
      have h' := mul_le_mul_of_nonneg_left h hη.le
      refine h'.trans (le_of_eq ?_)
      field_simp
    have hπP : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
        proj ((Z₁ + w • (Z₂ - Z₁)) l') = (Z₁ + w • (Z₂ - Z₁)) l' := fun l' hl' ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, map_add, map_smul, map_sub,
        hπ₁ l' hl', hπ₂ l' hl']
    have hJ := norm_currentRemainder_le_scaled e proj W hproj hη hηℓ _ l hΞ hπP haR0
      (haR1.trans h2) hc0 (by linarith) hP hgP hS
    have hmono : (c + (a₀ + R * b)) * (a₀ + R * b) ≤ (c + (2 * a₀ + c)) * (2 * a₀ + c) := by
      gcongr
    have hK0 : 0 ≤ K := by
      have : (1 : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
      have : (0 : ℝ) ≤ 37 + 32 * Real.exp 4 / 3 := by positivity
      positivity
    have hJ' : ℓ ^ 3 * ‖currentRemainder e proj W η (Z₁ + w • (Z₂ - Z₁)) l‖ ≤
        K * ((c + (a₀ + R * b)) * (a₀ + R * b)) := hJ
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hJ'.trans (by
      have := mul_le_mul_of_nonneg_left hmono hK0
      linarith)
  have hmv := Complex.norm_sub_le_of_forall_mem_sphere_norm_le hψd hR hK
  rw [hψ1, hψ0] at hmv
  have := mul_le_mul_of_nonneg_left hmv (pow_nonneg hℓ.le 3)
  refine this.trans (le_of_eq ?_)
  field_simp

/-- **(J14)**, the Lipschitz bound of the local current remainder (rs19 §15.6 Step 5, [CA]
I:10362–10515): for increments `Z₁, Z₂` with the bounds of (J13) at amplitude `a₀`, difference
at amplitude `b` (rs19's `‖A₂ - A₁‖_ℓ ≤ b`), staple transports of `W` within `c (η/ℓ)²` of `1`,
`2 a₀ + c ≤ 1` and `π` as in (J13), `ℓ³ ‖F(Z₂) - F(Z₁)‖ ≤ 4 C_F (c + a₀) b`,
`C_F = n_d (37 + 32 e⁴ / 3)`. Proof: Cauchy on circles of radius `(a₀ + c) / b'` about the
segment, `b' = min b (2 a₀)` (`norm_currentRemainder_sub_le_div`). -/
theorem norm_currentRemainder_sub_le_scaled
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A))
    {η ℓ : ℝ} (hη : 0 < η) (hηℓ : η ≤ ℓ) (Z₁ Z₂ : LatticeLink X ι → A) (l : LatticeLink X ι)
    {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Z₁ l') = Z₁ l')
    (hπ₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Z₂ l') = Z₂ l')
    {a₀ b c : ℝ} (ha₀ : 0 ≤ a₀) (hc0 : 0 ≤ c) (h2 : 2 * a₀ + c ≤ 1)
    (hY₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z₁ l'‖ ≤ η / ℓ * a₀)
    (hY₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z₂ l'‖ ≤ η / ℓ * a₀)
    (hg₁ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * ‖covariantGrad e η W Z₁ ν l'‖ ≤ (η / ℓ) ^ 2 * a₀)
    (hg₂ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * ‖covariantGrad e η W Z₂ ν l'‖ ≤ (η / ℓ) ^ 2 * a₀)
    (hYd : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z₂ l' - Z₁ l'‖ ≤ η / ℓ * b)
    (hgd : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * ‖covariantGrad e η W Z₂ ν l' - covariantGrad e η W Z₁ ν l'‖ ≤ (η / ℓ) ^ 2 * b)
    (hS : ∀ ν b, ‖((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤
      c * (η / ℓ) ^ 2) :
    ℓ ^ 3 * ‖currentRemainder e proj W η Z₂ l - currentRemainder e proj W η Z₁ l‖ ≤
      4 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3)) * (c + a₀) * b := by
  set K := 2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3)
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  have hηℓ' : 0 < η / ℓ := div_pos hη hℓ
  have hK0 : 0 ≤ K := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
    have : (0 : ℝ) ≤ 37 + 32 * Real.exp 4 / 3 := by positivity
    positivity
  have hb : 0 ≤ b := by
    have h := (norm_nonneg _).trans (hYd l (hΞ l.dir).1)
    exact nonneg_of_mul_nonneg_right (by linarith) hηℓ'
  set b' := min b (2 * a₀) with hb'def
  have hb'0 : 0 ≤ b' := le_min hb (by positivity)
  have hb'b : b' ≤ b := min_le_left _ _
  have hb'a : b' ≤ 2 * a₀ := min_le_right _ _
  have hYd' : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖Z₂ l' - Z₁ l'‖ ≤ η / ℓ * b' := by
    intro l' hl'
    rw [hb'def, mul_min_of_nonneg _ _ hηℓ'.le]
    refine le_min (hYd l' hl') ((norm_sub_le _ _).trans ?_)
    linarith [hY₁ l' hl', hY₂ l' hl']
  have hgd' : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * ‖covariantGrad e η W Z₂ ν l' - covariantGrad e η W Z₁ ν l'‖ ≤ (η / ℓ) ^ 2 * b' := by
    intro ν l' hl'
    rw [hb'def, mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (hgd ν l' hl') ((mul_le_mul_of_nonneg_left (norm_sub_le _ _) hη.le).trans ?_)
    linarith [hg₁ ν l' hl', hg₂ ν l' hl']
  have hcore (R : ℝ) (hR : 0 < R) (hRb : R * b' ≤ a₀ + c) :=
    norm_currentRemainder_sub_le_div e proj W hproj hη hηℓ Z₁ Z₂ l hΞ hπ₁ hπ₂ ha₀ hc0 h2 hR
      hRb hY₁ hY₂ hg₁ hg₂ hYd' hgd' hS
  have hM0 : 0 ≤ K * ((c + (2 * a₀ + c)) * (2 * a₀ + c)) := by positivity
  have hrhs : 0 ≤ 4 * K * (c + a₀) * b := by positivity
  rcases hb'0.eq_or_lt with h0 | hpos
  · refine (le_zero_of_forall_le_div hM0 fun R hR ↦ ?_).trans hrhs
    exact hcore R hR (by rw [← h0, mul_zero]; positivity)
  · have ha₀' : 0 < a₀ + c := by linarith
    have hR : 0 < (a₀ + c) / b' := div_pos ha₀' hpos
    refine (hcore _ hR (le_of_eq (div_mul_cancel₀ _ hpos.ne'))).trans ?_
    rw [div_div_eq_mul_div, div_le_iff₀ ha₀']
    calc K * ((c + (2 * a₀ + c)) * (2 * a₀ + c)) * b' =
          (2 * K * (a₀ + c)) * ((2 * a₀ + c) * b') := by ring
      _ ≤ (2 * K * (a₀ + c)) * ((2 * (a₀ + c)) * b) := by
          gcongr
          · linarith
      _ = 4 * K * (c + a₀) * b * (a₀ + c) := by ring

end LipschitzRemainder

section LipschitzGroup

variable [AddCommGroup X] [Finite X] [Fintype ι] [LinearOrder ι] (e : ι → X)
  (proj : A →L[ℂ] A) {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
  (W : LatticeLink X ι → Γ)

/-- **The Cauchy step of (R4-41)**: for increments `η Y₁, η Y₂` with the bounds of (R4-40) at
amplitude `a₀`, difference at amplitude `b`, `2 a₀ + c ≤ 1` and any `ρ > 0` with
`ρ b ≤ a₀ + c`, `ℓ³ ‖F(Y₂) - F(Y₁)‖ ≤ R²⁰ C_F (2 a₀ + 2 c) (2 a₀ + c) / ρ`: the circles of
radius `ρ` about the segment stay in the ball of amplitude `2 a₀ + c` of (R4-40). -/
theorem norm_currentRemainder_smul_sub_le_div
    (hproj : ∀ (g : Γ) (a : A),
      proj (ConjAct.smulOneHom A g • a) = ConjAct.smulOneHom A g • proj a)
    {η ℓ : ℝ} (hη : 0 < η) (hηℓ : η ≤ ℓ) (Y₁ Y₂ : LatticeLink X ι → A) (l : LatticeLink X ι)
    {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Y₁ l') = Y₁ l')
    (hπ₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Y₂ l') = Y₂ l')
    {R a₀ b c ρ : ℝ} (hR : 1 ≤ R) (h2 : 2 * a₀ + c ≤ 1) (hρ : 0 < ρ) (hρb : ρ * b ≤ a₀ + c)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hh₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖Y₁ l'‖ ≤ a₀)
    (hh₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖Y₂ l'‖ ≤ a₀)
    (hg₁ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W Y₁ ν l'‖ ≤ a₀)
    (hg₂ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W Y₂ ν l'‖ ≤ a₀)
    (hhd : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖(Y₂ - Y₁) l'‖ ≤ b)
    (hgd : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W (Y₂ - Y₁) ν l'‖ ≤ b)
    (hS : ∀ ν b, ‖pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) - 1‖ ≤
        c * (η / ℓ) ^ 2 ∧
      ‖(pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) - 1‖ ≤ c * (η / ℓ) ^ 2) :
    ℓ ^ 3 * ‖currentRemainder e proj W η (η • Y₂) l - currentRemainder e proj W η (η • Y₁) l‖ ≤
      R ^ 20 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3)) *
        ((c + (2 * a₀ + c)) * (2 * a₀ + c)) / ρ := by
  have := Fintype.ofFinite X
  set K := R ^ 20 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3))
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  have ha₀ : 0 ≤ a₀ := (mul_nonneg hℓ.le (norm_nonneg _)).trans (hh₁ l (hΞ l.dir).1)
  have hc0 : 0 ≤ c := by
    have h0 := (norm_nonneg _).trans (hS l.dir true).1
    exact le_of_mul_le_mul_right (by simpa using h0) (by positivity : 0 < (η / ℓ) ^ 2)
  have hb : 0 ≤ b := (mul_nonneg hℓ.le (norm_nonneg _)).trans (hhd l (hΞ l.dir).1)
  set ψ : ℂ → A := fun w ↦ currentRemainder e proj W η (η • Y₁ + w • (η • Y₂ - η • Y₁)) l
  have hψd : Differentiable ℂ ψ := fun w ↦
    (analyticAt_currentRemainder e W proj η l _).differentiableAt.comp w
      ((differentiableAt_const _).add (differentiableAt_id.smul_const (η • Y₂ - η • Y₁)))
  have hψ1 : ψ 1 = currentRemainder e proj W η (η • Y₂) l := by simp [ψ]
  have hψ0 : ψ 0 = currentRemainder e proj W η (η • Y₁) l := by simp [ψ]
  have hK : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ w ∈ Metric.sphere (s : ℂ) ρ,
      ‖ψ w‖ ≤ K * ((c + (2 * a₀ + c)) * (2 * a₀ + c)) / ℓ ^ 3 := by
    intro s hs0 hs1 w hw
    rw [mem_sphere_iff_norm] at hw
    have haR1 : a₀ + ρ * b ≤ 2 * a₀ + c := by linarith
    have hYw : η • Y₁ + w • (η • Y₂ - η • Y₁) = η • (Y₁ + w • (Y₂ - Y₁)) := by
      funext l'
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ← Complex.coe_smul]
      module
    have hP : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
        ℓ * ‖(Y₁ + w • (Y₂ - Y₁)) l'‖ ≤ a₀ + ρ * b := fun l' hl' ↦ by
      have k₁ : ‖Y₁ l'‖ ≤ a₀ / ℓ := by rw [le_div_iff₀ hℓ, mul_comm]; exact hh₁ l' hl'
      have k₂ : ‖Y₂ l'‖ ≤ a₀ / ℓ := by rw [le_div_iff₀ hℓ, mul_comm]; exact hh₂ l' hl'
      have k₃ : ‖Y₂ l' - Y₁ l'‖ ≤ b / ℓ := by rw [le_div_iff₀ hℓ, mul_comm]; exact hhd l' hl'
      have h := mul_le_mul_of_nonneg_left (norm_add_smul_sub_le _ _ hs0 hs1 k₁ k₂ k₃ hw) hℓ.le
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
      refine h.trans (le_of_eq ?_)
      field_simp
    have hgP : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
        ℓ ^ 2 * ‖covariantGrad e η W (Y₁ + w • (Y₂ - Y₁)) ν l'‖ ≤ a₀ + ρ * b := by
      intro ν l' hl'
      have hℓ2 : 0 < ℓ ^ 2 := by positivity
      rw [covariantGrad_add_smul_sub]
      have k₁ : ‖covariantGrad e η W Y₁ ν l'‖ ≤ a₀ / ℓ ^ 2 := by
        rw [le_div_iff₀ hℓ2, mul_comm]; exact hg₁ ν l' hl'
      have k₂ : ‖covariantGrad e η W Y₂ ν l'‖ ≤ a₀ / ℓ ^ 2 := by
        rw [le_div_iff₀ hℓ2, mul_comm]; exact hg₂ ν l' hl'
      have k₃ : ‖covariantGrad e η W Y₂ ν l' - covariantGrad e η W Y₁ ν l'‖ ≤ b / ℓ ^ 2 := by
        rw [le_div_iff₀ hℓ2, mul_comm, ← covariantGrad_sub_field]; exact hgd ν l' hl'
      have h := mul_le_mul_of_nonneg_left (norm_add_smul_sub_le _ _ hs0 hs1 k₁ k₂ k₃ hw) hℓ2.le
      refine h.trans (le_of_eq ?_)
      field_simp
    have hπP : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
        proj ((Y₁ + w • (Y₂ - Y₁)) l') = (Y₁ + w • (Y₂ - Y₁)) l' := fun l' hl' ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, map_add, map_smul, map_sub,
        hπ₁ l' hl', hπ₂ l' hl']
    have hJ := norm_currentRemainder_smul_le_scaled e proj W hproj hη hηℓ _ l hΞ hπP hR
      (haR1.trans h2) hW hP hgP hS
    have hmono : (c + (a₀ + ρ * b)) * (a₀ + ρ * b) ≤ (c + (2 * a₀ + c)) * (2 * a₀ + c) := by
      have : 0 ≤ a₀ + ρ * b := by positivity
      gcongr
    have hK0 : 0 ≤ K := by
      have : (1 : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
      have : (0 : ℝ) ≤ 37 + 32 * Real.exp 4 / 3 := by positivity
      have : 0 ≤ R := zero_le_one.trans hR
      positivity
    simp only [ψ, hYw]
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hJ.trans (mul_le_mul_of_nonneg_left hmono hK0)
  have hmv := Complex.norm_sub_le_of_forall_mem_sphere_norm_le hψd hρ hK
  rw [hψ1, hψ0] at hmv
  have := mul_le_mul_of_nonneg_left hmv (pow_nonneg hℓ.le 3)
  refine this.trans (le_of_eq ?_)
  field_simp

/-- **(R4-41)** (rs19 §31.2), the Lipschitz bound of the local current remainder at a complex
background, in the C*-norm: for increments `η Y₁, η Y₂` with the bounds of (R4-40) at amplitude
`a₀`, `ℓ ‖Y₂ - Y₁‖ ≤ b` and `ℓ² ‖∇_W (Y₂ - Y₁)‖ ≤ b` on the staples of `l`, staple transports of
`W` and their inverses within `c (η/ℓ)²` of `1`, `2 a₀ + c ≤ 1`, `‖W^{±1} • 1‖ ≤ R`, `1 ≤ R`,
and `π` as in (R4-38), `ℓ³ ‖F(Y₂) - F(Y₁)‖ ≤ 4 R²⁰ C_F (c + a₀) b`, `C_F` of (J13). Proof:
Cauchy on circles of radius `(a₀ + c) / b'` about the segment, `b' = min b (2 a₀)`
(`norm_currentRemainder_smul_sub_le_div`). -/
theorem norm_currentRemainder_smul_sub_le_scaled
    (hproj : ∀ (g : Γ) (a : A),
      proj (ConjAct.smulOneHom A g • a) = ConjAct.smulOneHom A g • proj a)
    {η ℓ : ℝ} (hη : 0 < η) (hηℓ : η ≤ ℓ) (Y₁ Y₂ : LatticeLink X ι → A) (l : LatticeLink X ι)
    {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Y₁ l') = Y₁ l')
    (hπ₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Y₂ l') = Y₂ l')
    {R a₀ b c : ℝ} (hR : 1 ≤ R) (h2 : 2 * a₀ + c ≤ 1)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hh₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖Y₁ l'‖ ≤ a₀)
    (hh₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖Y₂ l'‖ ≤ a₀)
    (hg₁ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W Y₁ ν l'‖ ≤ a₀)
    (hg₂ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W Y₂ ν l'‖ ≤ a₀)
    (hhd : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖(Y₂ - Y₁) l'‖ ≤ b)
    (hgd : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W (Y₂ - Y₁) ν l'‖ ≤ b)
    (hS : ∀ ν b, ‖pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) - 1‖ ≤
        c * (η / ℓ) ^ 2 ∧
      ‖(pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) - 1‖ ≤ c * (η / ℓ) ^ 2) :
    ℓ ^ 3 * ‖currentRemainder e proj W η (η • Y₂) l - currentRemainder e proj W η (η • Y₁) l‖ ≤
      4 * (R ^ 20 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3))) *
        (c + a₀) * b := by
  set K := R ^ 20 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3))
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  have ha₀ : 0 ≤ a₀ := (mul_nonneg hℓ.le (norm_nonneg _)).trans (hh₁ l (hΞ l.dir).1)
  have hc0 : 0 ≤ c := by
    have h0 := (norm_nonneg _).trans (hS l.dir true).1
    exact le_of_mul_le_mul_right (by simpa using h0) (by positivity : 0 < (η / ℓ) ^ 2)
  have hK0 : 0 ≤ K := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
    have : (0 : ℝ) ≤ 37 + 32 * Real.exp 4 / 3 := by positivity
    have : 0 ≤ R := zero_le_one.trans hR
    positivity
  have hb : 0 ≤ b := (mul_nonneg hℓ.le (norm_nonneg _)).trans (hhd l (hΞ l.dir).1)
  set b' := min b (2 * a₀) with hb'def
  have hb'0 : 0 ≤ b' := le_min hb (by positivity)
  have hb'a : b' ≤ 2 * a₀ := min_le_right _ _
  have hb'b : b' ≤ b := min_le_left _ _
  have hhd' : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖(Y₂ - Y₁) l'‖ ≤ b' := by
    intro l' hl'
    rw [hb'def]
    refine le_min (hhd l' hl') ?_
    have := mul_le_mul_of_nonneg_left (norm_sub_le (Y₂ l') (Y₁ l')) hℓ.le
    rw [Pi.sub_apply]
    linarith [hh₁ l' hl', hh₂ l' hl']
  have hgd' : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W (Y₂ - Y₁) ν l'‖ ≤ b' := by
    intro ν l' hl'
    rw [hb'def]
    refine le_min (hgd ν l' hl') ?_
    rw [covariantGrad_sub_field]
    have := mul_le_mul_of_nonneg_left (norm_sub_le (covariantGrad e η W Y₂ ν l')
      (covariantGrad e η W Y₁ ν l')) (by positivity : (0 : ℝ) ≤ ℓ ^ 2)
    linarith [hg₁ ν l' hl', hg₂ ν l' hl']
  have hcore (ρ : ℝ) (hρ : 0 < ρ) (hρb : ρ * b' ≤ a₀ + c) :=
    norm_currentRemainder_smul_sub_le_div e proj W hproj hη hηℓ Y₁ Y₂ l hΞ hπ₁ hπ₂ hR h2 hρ
      hρb hW hh₁ hh₂ hg₁ hg₂ hhd' hgd' hS
  have hM0 : 0 ≤ K * ((c + (2 * a₀ + c)) * (2 * a₀ + c)) := by positivity
  have hrhs : 0 ≤ 4 * K * (c + a₀) * b := by positivity
  rcases hb'0.eq_or_lt with h0 | hpos
  · refine (le_zero_of_forall_le_div hM0 fun ρ hρ ↦ ?_).trans hrhs
    exact hcore ρ hρ (by rw [← h0, mul_zero]; positivity)
  · have ha₀' : 0 < a₀ + c := by linarith
    have hρ : 0 < (a₀ + c) / b' := div_pos ha₀' hpos
    refine (hcore _ hρ (le_of_eq (div_mul_cancel₀ _ hpos.ne'))).trans ?_
    rw [div_div_eq_mul_div, div_le_iff₀ ha₀']
    calc K * ((c + (2 * a₀ + c)) * (2 * a₀ + c)) * b' =
          (2 * K * (a₀ + c)) * ((2 * a₀ + c) * b') := by ring
      _ ≤ (2 * K * (a₀ + c)) * ((2 * (a₀ + c)) * b) := by
          gcongr
          · linarith
      _ = 4 * K * (c + a₀) * b * (a₀ + c) := by ring

end LipschitzGroup

/-! ### (R5-10): the remainder against its linear part, by a fixed-radius Cauchy step -/

section CauchyRemainder

variable [AddCommGroup X] [Finite X] [Fintype ι] [LinearOrder ι] (e : ι → X)
  (proj : A →L[ℂ] A) {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
  (W : LatticeLink X ι → Γ)

/-- **(R5-10)** (rs19 §34.2), the current remainder against its linear part at `0`: with the
hypotheses of (R4-40), `c ≤ 1` and `a ≤ 1/4`, `ℓ³ ‖F(W, Y)(l) - DF(0)[η Y](l)‖ ≤ 6 R²⁰ C_F a²`,
`DF(0)` the derivative of `Z ↦ F(W, Z)(l)` at `0` ([CA]'s `F(U, A)` is `F(W, η A)`, its `F₁ A` is
`DF(0)[η A]`). The circle `|z| = 1/2` has fixed radius, so no term linear in `c` survives. Proof:
the fixed-radius Cauchy step `Complex.norm_sub_fderiv_apply_le_six_mul_of_norm_le_mul` on the
fields fixed by `π` on the read, gauge `max (ℓ sup ‖Y‖, ℓ² sup ‖∇_W Y‖)`, bound (R4-40). -/
theorem norm_currentRemainder_smul_sub_fderiv_le
    (hproj : ∀ (g : Γ) (a : A),
      proj (ConjAct.smulOneHom A g • a) = ConjAct.smulOneHom A g • proj a)
    {η ℓ : ℝ} (hη : 0 < η) (hηℓ : η ≤ ℓ) (Y : LatticeLink X ι → A) (l : LatticeLink X ι)
    {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Y l') = Y l')
    {R a c : ℝ} (hR : 1 ≤ R) (hc1 : c ≤ 1) (ha : a ≤ 1 / 4)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hh : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖Y l'‖ ≤ a)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W Y ν l'‖ ≤ a)
    (hS : ∀ ν b, ‖pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) - 1‖ ≤
        c * (η / ℓ) ^ 2 ∧
      ‖(pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) - 1‖ ≤ c * (η / ℓ) ^ 2) :
    ℓ ^ 3 * ‖currentRemainder e proj W η (η • Y) l -
        fderiv ℂ (fun Z ↦ currentRemainder e proj W η Z l) 0 (η • Y)‖ ≤
      6 * (R ^ 20 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3))) *
        a ^ 2 := by
  classical
  have := Fintype.ofFinite X
  set K := R ^ 20 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3))
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  have ha0 : 0 ≤ a := (mul_nonneg hℓ.le (norm_nonneg _)).trans (hh l (hΞ l.dir).1)
  have hc0 : 0 ≤ c := by
    have h0 := (norm_nonneg _).trans (hS l.dir true).1
    exact le_of_mul_le_mul_right (by simpa using h0) (by positivity : 0 < (η / ℓ) ^ 2)
  have hK0 : 0 ≤ K := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
    have : (0 : ℝ) ≤ 37 + 32 * Real.exp 4 / 3 := by positivity
    have : 0 ≤ R := zero_le_one.trans hR
    positivity
  -- the fields fixed by `π` on the read
  let V : Submodule ℂ (LatticeLink X ι → A) :=
    { carrier := {Z | ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Z l') = Z l'}
      add_mem' := fun {Z₁ Z₂} h₁ h₂ l' hl' ↦ by
        simp only [Pi.add_apply, map_add, h₁ l' hl', h₂ l' hl']
      zero_mem' := fun l' _ ↦ by simp
      smul_mem' := fun z Z hZ l' hl' ↦ by simp only [Pi.smul_apply, map_smul, hZ l' hl'] }
  set F : (LatticeLink X ι → A) → A := fun Z ↦ currentRemainder e proj W η Z l with hFdef
  have hFd : Differentiable ℂ F := fun Z ↦
    (analyticAt_currentRemainder e W proj η l Z).differentiableAt
  let L : V →L[ℂ] (LatticeLink X ι → A) := (η : ℂ) • V.subtypeL
  have hL (v : V) : L v = η • (v : LatticeLink X ι → A) := by
    rw [← Complex.coe_smul]
    rfl
  -- the read gauge
  let S₁ : V → NNReal := fun v ↦ (Finset.univ.filter fun l' : LatticeLink X ι ↦ l'.site ∈ Ξ).sup
    fun l' ↦ ‖(v : LatticeLink X ι → A) l'‖₊
  let S₂ : V → NNReal := fun v ↦
    (Finset.univ.filter fun p : ι × LatticeLink X ι ↦ p.2.site ∈ Ξ).sup
      fun p ↦ ‖covariantGrad e η W (v : LatticeLink X ι → A) p.1 p.2‖₊
  let ga : V → ℝ := fun v ↦ max (ℓ * S₁ v) (ℓ ^ 2 * S₂ v)
  have hgrad (z : ℂ) (Z : LatticeLink X ι → A) (ν : ι) (l' : LatticeLink X ι) :
      covariantGrad e η W (z • Z) ν l' = z • covariantGrad e η W Z ν l' := by
    have h := covariantGrad_add_smul_sub e η W (0 : LatticeLink X ι → A) Z z ν l'
    have h0 : covariantGrad e η W (0 : LatticeLink X ι → A) ν l' = 0 := by
      simp [covariantGrad_apply_smul]
    simpa [h0] using h
  have hga (z : ℂ) (v : V) : ga (z • v) = ‖z‖ * ga v := by
    have h₁ : S₁ (z • v) = ‖z‖₊ * S₁ v := by
      simp only [S₁, Submodule.coe_smul, Pi.smul_apply, nnnorm_smul, NNReal.mul_finset_sup]
    have h₂ : S₂ (z • v) = ‖z‖₊ * S₂ v := by
      simp only [S₂, Submodule.coe_smul, hgrad, nnnorm_smul, NNReal.mul_finset_sup]
    simp only [ga, h₁, h₂, NNReal.coe_mul, coe_nnnorm]
    rw [mul_max_of_nonneg _ _ (norm_nonneg z)]
    congr 1 <;> ring
  have hle₁ (v : V) (l' : LatticeLink X ι) (hl' : l'.site ∈ Ξ) :
      ℓ * ‖(v : LatticeLink X ι → A) l'‖ ≤ ga v := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hℓ.le) (le_max_left _ _)
    exact_mod_cast Finset.le_sup (f := fun l' ↦ ‖(v : LatticeLink X ι → A) l'‖₊)
      (Finset.mem_filter.2 ⟨Finset.mem_univ l', hl'⟩)
  have hle₂ (v : V) (ν : ι) (l' : LatticeLink X ι) (hl' : l'.site ∈ Ξ) :
      ℓ ^ 2 * ‖covariantGrad e η W (v : LatticeLink X ι → A) ν l'‖ ≤ ga v := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (le_max_right _ _)
    exact_mod_cast Finset.le_sup
      (f := fun p : ι × LatticeLink X ι ↦ ‖covariantGrad e η W (v : LatticeLink X ι → A) p.1 p.2‖₊)
      (Finset.mem_filter.2 ⟨Finset.mem_univ (ν, l'), hl'⟩)
  have hK (v : V) (hv : ga v ≤ 1) : ‖(F ∘ L) v‖ ≤ K / ℓ ^ 3 * (c + ga v) * ga v := by
    have h := norm_currentRemainder_smul_le_scaled e proj W hproj hη hηℓ v l hΞ
      (fun l' hl' ↦ v.2 l' hl') hR hv hW (hle₁ v) (hle₂ v) hS
    have h' : ℓ ^ 3 * ‖F (η • (v : LatticeLink X ι → A))‖ ≤ K * ((c + ga v) * ga v) := h
    rw [Function.comp_apply, hL, div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity), mul_comm]
    exact h'.trans (le_of_eq (by ring))
  set v : V := ⟨Y, hπ⟩
  have hv0 : 0 ≤ ga v := (mul_nonneg hℓ.le (norm_nonneg _)).trans (hle₁ v l (hΞ l.dir).1)
  have hva : ga v ≤ a := by
    refine max_le ?_ ?_
    · have h0 : 0 ≤ a / ℓ := by positivity
      have hs : S₁ v ≤ Real.toNNReal (a / ℓ) := Finset.sup_le fun l' hl' ↦ by
        rw [Real.le_toNNReal_iff_coe_le h0, coe_nnnorm, le_div_iff₀ hℓ, mul_comm]
        exact hh l' (Finset.mem_filter.1 hl').2
      have := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) hℓ.le
      rwa [Real.coe_toNNReal _ h0, mul_div_cancel₀ _ hℓ.ne'] at this
    · have hℓ2 : 0 < ℓ ^ 2 := by positivity
      have h0 : 0 ≤ a / ℓ ^ 2 := by positivity
      have hs : S₂ v ≤ Real.toNNReal (a / ℓ ^ 2) := Finset.sup_le fun p hp ↦ by
        rw [Real.le_toNNReal_iff_coe_le h0, coe_nnnorm, le_div_iff₀ hℓ2, mul_comm]
        exact hg p.1 p.2 (Finset.mem_filter.1 hp).2
      have := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) hℓ2.le
      rwa [Real.coe_toNNReal _ h0, mul_div_cancel₀ _ hℓ2.ne'] at this
  have h6 := Complex.norm_sub_fderiv_apply_le_six_mul_of_norm_le_mul (hFd.comp L.differentiable)
    ga hga hc0 hc1 hK hv0 (hva.trans ha)
  have hD : fderiv ℂ (F ∘ L) 0 v = fderiv ℂ F 0 (L v) := by
    rw [fderiv_comp _ (hFd _) L.differentiableAt, ContinuousLinearMap.fderiv, map_zero]
    rfl
  rw [hD, Function.comp_apply, hL] at h6
  have hsq : ga v ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hv0 hva 2
  have h6' := h6.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have := mul_le_mul_of_nonneg_left h6' (pow_nonneg hℓ.le 3)
  refine this.trans (le_of_eq ?_)
  field_simp

end CauchyRemainder

/-! ### (R5-12): the current and the curl-curl at the base -/

section BaseBounds

variable [AddCommGroup X] [Fintype ι] [LinearOrder ι] (e : ι → X) (proj : A →L[ℂ] A)
  {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ)

omit [LinearOrder ι] [IsScalarTower Γ A A] in
/-- **The current at the base** (rs19 (R5-12)): with the staple transports of `W` and their
inverses within `ε` of `1`, `‖J(W)(l)‖ ≤ |ξ|⁻³ ‖π‖ (d - 1) 2 ε`: `‖Im_c P‖ ≤ ε` for each staple,
the staples along `l` contribute `0`. -/
theorem norm_current_smul_le (ξ : ℝ) (l : LatticeLink X ι) {ε : ℝ}
    (hS : ∀ ν b, ‖pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) - 1‖ ≤ ε ∧
      ‖(pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) - 1‖ ≤ ε) :
    ‖current e proj ξ W l‖ ≤ |ξ ^ 3|⁻¹ * (‖proj‖ * ((Fintype.card ι - 1) * (2 * ε))) := by
  classical
  have him (g : Γ) (h₁ : ‖g • (1 : A) - 1‖ ≤ ε) (h₂ : ‖g⁻¹ • (1 : A) - 1‖ ≤ ε) :
      ‖unitsImPart (A := A) g‖ ≤ ε := by
    have e₁ : g • (1 : A) - g⁻¹ • (1 : A) = (g • (1 : A) - 1) - (g⁻¹ • (1 : A) - 1) := by abel
    have hI : ‖(2 * I)⁻¹‖ = 1 / 2 := by simp
    rw [unitsImPart, norm_smul, e₁, hI]
    have := norm_sub_le (g • (1 : A) - 1) (g⁻¹ • (1 : A) - 1)
    linarith
  have hν (ν : ι) : ‖∑ b : Bool, proj (unitsImPart (A := A)
      (pathHolonomy e W l.site (stapleWord l.dir ν b)))‖ ≤
      if ν = l.dir then 0 else ‖proj‖ * (2 * ε) := by
    split_ifs with hνμ
    · subst hνμ
      simp [pathHolonomy_stapleWord_self, unitsImPart_one]
    · rw [Fintype.sum_bool]
      refine (norm_add_le _ _).trans ?_
      have k₁ := (proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (him _ (hS ν true).1 (hS ν true).2) (norm_nonneg proj))
      have k₂ := (proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (him _ (hS ν false).1 (hS ν false).2) (norm_nonneg proj))
      linarith
  rw [current, norm_smul, norm_inv, Real.norm_eq_abs]
  gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ ↦ hν ν).trans (le_of_eq ?_))
  have hK (ν : ι) : (if ν = l.dir then (0 : ℝ) else ‖proj‖ * (2 * ε)) =
      ‖proj‖ * (2 * ε) - if ν = l.dir then ‖proj‖ * (2 * ε) else 0 := by split_ifs <;> ring
  simp only [hK, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

omit [LinearOrder ι] [IsScalarTower Γ A A] in
/-- **(R5-12), the current** (rs19 §34.2): with the staple transports of `W` and their inverses
within `c (η/ℓ)²` of `1`, `0 < η`, `0 < ℓ`, `‖J₀(l)‖ ≤ n_d c / (η ℓ²)`, `n_d = 2 (d - 1) ‖π‖`. -/
theorem norm_current_smul_le_scaled {η ℓ : ℝ} (hη : 0 < η) (hℓ : 0 < ℓ) (l : LatticeLink X ι)
    {c : ℝ}
    (hS : ∀ ν b, ‖pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) - 1‖ ≤
        c * (η / ℓ) ^ 2 ∧
      ‖(pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) - 1‖ ≤ c * (η / ℓ) ^ 2) :
    ‖current e proj η W l‖ ≤ 2 * (Fintype.card ι - 1) * ‖proj‖ * c / (η * ℓ ^ 2) := by
  refine (norm_current_smul_le e proj W η l hS).trans (le_of_eq ?_)
  rw [abs_of_pos (pow_pos hη 3)]
  field_simp

/-- **(R5-12), the curl-curl** (rs19 §34.2): for `‖W^{±1} • 1‖ ≤ R`, `1 ≤ R`, and `‖∇_W Y‖ ≤ g`
on the links with site in `Ξ` (the read of `l`), `‖D⋆ T (η Y)(l)‖ ≤ 2 ν R² g / η`,
`ν = 2 (d - 1)` (`curlAdjointCurl e W η (η • Y)`, rs19's `B A`): each square curl is a difference
of two covariant differences (`smul_covariantGrad_sub_eq_covariantSquareCurl`), at most `2 η² g`,
its transport costs `R²`. It is not small in the force norm (`η⁻¹`). -/
theorem norm_curlAdjointCurl_smul_le {η : ℝ} (hη : 0 < η) (Y : LatticeLink X ι → A)
    (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    {R g : ℝ} (hR : 1 ≤ R)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ → ‖covariantGrad e η W Y ν l'‖ ≤ g) :
    ‖curlAdjointCurl e W η (η • Y) l‖ ≤ 2 * (2 * (Fintype.card ι - 1)) * R ^ 2 * g / η := by
  classical
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hg0 : 0 ≤ g := (norm_nonneg _).trans (hg l.dir l (hΞ l.dir).1)
  have hT (y : X) (hy : y ∈ Ξ) (ν : ι) :
      ‖covariantSquareCurl e W (η • Y) y l.dir ν‖ ≤ 2 * η ^ 2 * g := by
    rw [← smul_covariantGrad_sub_eq_covariantSquareCurl e W hη.ne', covariantGrad_smul_field,
      covariantGrad_smul_field, smul_smul, smul_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    have m₁ := mul_le_mul_of_nonneg_left (hg l.dir ⟨y, ν⟩ hy) (mul_self_nonneg η)
    have m₂ := mul_le_mul_of_nonneg_left (hg ν ⟨y, l.dir⟩ hy) (mul_self_nonneg η)
    linarith
  have hν (ν : ι) : ‖covariantSquareCurl e W (η • Y) l.site l.dir ν -
      (ConjAct.smulOneHom A (W ⟨l.site - e ν, ν⟩))⁻¹ •
        covariantSquareCurl e W (η • Y) (l.site - e ν) l.dir ν‖ ≤
      if ν = l.dir then 0 else (1 + R ^ 2) * (2 * η ^ 2 * g) := by
    split_ifs with hνμ
    · subst hνμ
      simp
    · obtain ⟨hx, -, -, hxν', -⟩ := hΞ ν
      have h₁ := (hW ⟨l.site - e ν, ν⟩ hxν').1
      have h₂ := (hW ⟨l.site - e ν, ν⟩ hxν').2
      have hTy := hT _ hxν' ν
      have hAd : ‖(ConjAct.smulOneHom A (W ⟨l.site - e ν, ν⟩))⁻¹ •
          covariantSquareCurl e W (η • Y) (l.site - e ν) l.dir ν‖ ≤ R ^ 2 * (2 * η ^ 2 * g) := by
        rw [← map_inv]
        refine (ConjAct.norm_smulOneHom_smul_le _ _).trans ?_
        rw [inv_inv]
        have k := mul_le_mul (mul_le_mul h₂ hTy (norm_nonneg _) hR0) h₁ (norm_nonneg _)
          (by positivity)
        exact k.trans (le_of_eq (by ring))
      refine (norm_sub_le _ _).trans ?_
      exact (add_le_add (hT _ hx ν) hAd).trans (le_of_eq (by ring))
  rw [curlAdjointCurl_eq_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (pow_pos hη 3)]
  have hs : ‖∑ ν, (covariantSquareCurl e W (η • Y) l.site l.dir ν -
      (ConjAct.smulOneHom A (W ⟨l.site - e ν, ν⟩))⁻¹ •
        covariantSquareCurl e W (η • Y) (l.site - e ν) l.dir ν)‖ ≤
      (Fintype.card ι - 1) * ((1 + R ^ 2) * (2 * η ^ 2 * g)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ ↦ hν ν).trans (le_of_eq ?_))
    have hK (ν : ι) : (if ν = l.dir then (0 : ℝ) else (1 + R ^ 2) * (2 * η ^ 2 * g)) =
        (1 + R ^ 2) * (2 * η ^ 2 * g) - if ν = l.dir then (1 + R ^ 2) * (2 * η ^ 2 * g) else 0 := by
      split_ifs <;> ring
    simp only [hK, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hd : (0 : ℝ) ≤ Fintype.card ι - 1 := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
    linarith
  have hR2 : 1 + R ^ 2 ≤ 2 * R ^ 2 := by nlinarith
  rw [inv_mul_le_iff₀ (pow_pos hη 3)]
  refine ((hs.trans (le_of_eq (mul_assoc _ _ _).symm)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR2 hd) (by positivity))).trans (le_of_eq ?_)
  field_simp

end BaseBounds

end LatticeGauge
