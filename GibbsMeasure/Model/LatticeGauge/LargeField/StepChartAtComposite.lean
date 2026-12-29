/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtColumn
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverage

/-!
# The composite T2-1′ at link-small level backgrounds (CMP 98 (130)–(133) along the bridge (150))

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (127), (130)–(133), (150) (extract D l.147, l.191–221, l.337):
the induction of Proposition 4 along the levels of the continued chart `towerNewCoordC` of the
new averages of (0.4), each level one step `stepChartAt (stepNewAverageUnits F L)` at its level
background `exp (i Y_m)` (the bridge `towerNewCoordC_eq_stepChartAt_of_lt`). The level values stay
in the ball where `log` inverts `exp` (the growth (131)).
THE SCALES (extract D l.149: `U₁ = e^{iηA}`, `|A| < α₁`, `η = L^{-K}`): `Z` is the print's `ηA`, `e`
is `ηα₁`, and `Λ_m = L^{K-m} P_m`, `P_m = ∏_{m ≤ l < K} (1 + 2 d C₁′ α_{l+1} / L)`; `L^{K-m}` is the
print's `L^j η / η` and `P_m` is the print's `e^{O(1)(L^{2j} + ⋯ + L²) η² α₀}`. After this rescaling
the bounds are (130), (131), (133) in the print's own supremum norm, and `h1`, `h2` are the print's
conditions on `α₁` ((129), D l.169). WEAKER THAN THE PRINT: every level background is link-small and
its plaquette premise is on the whole level torus; `α_m` is a free premise (the print's is `2 α₀
(L^j η)²`, from Proposition 2) and the bounds are uniform in the depth only when `∑ α_m` is bounded
(`prod_add_le_pow_card_mul_exp`); in (130) the constant is larger than the print's by the fixed
factor `L (L − 1) / 2` when `8 B / r²` is read as the print's `C₁ L²`; the constants depend on `L`
and the algebra (the print: `C₂` depends on `d`).

* `towerNewAverageUnits_mul_inv_eq_stepNewAverageUnits_of_lt` — the value of level `i` of the
  twisted field is the quotient of the step at the level background (the identity inside the
  proof of the bridge, exported).
* `towerNewCoordC_self_of_localLog` — on the finest level the continued chart is the field, and
  `log` inverts `exp` at its values.
* `growth_le_of_step`, `closeness_le_of_step`, `prod_add_le_pow_card_mul_exp` — the arithmetic
  of one level of (130)–(131) and the bound of the product by `L^{K-m} e^{(∑ α) …}`.
* `IsStepChartAt.norm_towerNewCoordC_le` — **the composite T2-1′, the growth (131)**, with the
  bridge and `exp ∘ log = id` at every level.
* `IsStepChartAt.norm_towerNewCoordC_sub_le` — **the composite T2-1′, the closeness (130)/(133)**
  to a chain of the level linear parts.
* `exists_norm_towerNewCoordC_le` — the instance at the step of (0.4), constants before the
  threshold and the torus, the averages of the background from the loop bound.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The value of a level of the twisted field is the quotient of one step at the level
background** (CMP 98 (120)–(121), (127), (150); AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`,
`Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109);
the regular-background form is owed — here `Y` is any field with `exp (i Y)` the level
background, no smallness is read). Under the premises of `towerNewCoordC_eq_stepChartAt_of_lt`,
on every link `c` of level `i`, `Ū^{K-i}_{new}(exp (i Z) U)_c Ū^{K-i}(U)_c⁻¹` is
`S(V₀, exp (i z) V₀)_c S(V₀, V₀)_c⁻¹` with `V₀ = exp (i Y)`, `z` the continued chart of level
`i + 1` and `S M = stepNewAverageUnits F L M` (the identity inside the proof of the bridge,
exported alongside it). -/
theorem towerNewAverageUnits_mul_inv_eq_stepNewAverageUnits_of_lt {L N K : ℕ}
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i < K)
    {Y : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → A}
    (hY : Unitary.toUnits ∘ levelFieldN A L N K U (i + 1) = expField Y)
    (h0 : ∀ j, i ≤ j → j ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) j =
      Unitary.toUnits ∘ levelFieldN A L N K U j)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (hexp : ∀ c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      exp (localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) c : A) *
          (((levelFieldN A L N K U (i + 1) c)⁻¹ : unitary A) : A))) =
        (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) c : A) *
          (((levelFieldN A L N K U (i + 1) c)⁻¹ : unitary A) : A))
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c : A) *
        (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A) =
      ((stepNewAverageUnits F L (towerSize L N i) (expField Y)
        (expField (towerNewCoordC F U (i + 1) Z) * expField Y) c *
        (stepNewAverageUnits F L (towerSize L N i) (expField Y) (expField Y) c)⁻¹ : Aˣ) : A) := by
  have hYl : ∀ l, ((expField Y l : Aˣ) : A) = (levelFieldN A L N K U (i + 1) l : A) := fun l ↦ by
    rw [← hY, Function.comp_apply, Unitary.val_toUnits_apply]
  have hW : towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) =
      expField (towerNewCoordC F U (i + 1) Z) * expField Y := by
    funext l
    refine Units.ext ?_
    have hz : I • towerNewCoordC F U (i + 1) Z l = localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) l : A) *
          (((levelFieldN A L N K U (i + 1) l)⁻¹ : unitary A) : A)) := by
      simp only [towerNewCoordC, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
    rw [Pi.mul_apply, Units.val_mul, hYl, coe_expField, hz, hexp l, mul_assoc,
      ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, mul_one]
  have hS0 : stepNewAverageUnits F L (towerSize L N i) (expField Y) (expField Y) =
      Unitary.toUnits ∘ levelFieldN A L N K U i := by
    rw [← h0 i le_rfl hi.le, towerNewAverageUnits_of_lt F U _ hi, h0 (i + 1) (Nat.le_succ i) hi]
    exact congrArg₂ (stepNewAverageUnits F L (towerSize L N i)) hY.symm hY.symm
  have hS1 : towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i =
      stepNewAverageUnits F L (towerSize L N i) (expField Y)
        (expField (towerNewCoordC F U (i + 1) Z) * expField Y) := by
    rw [towerNewAverageUnits_of_lt F U _ hi]
    exact congrArg₂ (stepNewAverageUnits F L (towerSize L N i)) hY hW
  rw [hS1, hS0, Units.val_mul, Function.comp_apply, ← map_inv (Unitary.toUnits (R := A)),
    Unitary.val_toUnits_apply]

/-- **On the finest level the continued chart is the field** (CMP 98 (127): the composition of no
step): if `log (exp (i Z_l)) = i Z_l` on every link, then `towerNewCoordC F U K Z = Z`, and `log`
inverts `exp` at the values `exp (i Z_l) U_l U_l⁻¹` of level `K`. -/
theorem towerNewCoordC_self_of_localLog {L N K : ℕ} (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A}
    (hZ : ∀ l, localLog ℂ A (exp (I • Z l)) = I • Z l) :
    towerNewCoordC F U K Z = Z ∧ ∀ c : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      exp (localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) K c : A) *
          (((levelFieldN A L N K U K c)⁻¹ : unitary A) : A))) =
        (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) K c : A) *
          (((levelFieldN A L N K U K c)⁻¹ : unitary A) : A) := by
  have hq : ∀ c : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) K c : A) *
        (((levelFieldN A L N K U K c)⁻¹ : unitary A) : A) = exp (I • Z c) := fun c ↦ by
    rw [towerNewAverageUnits_self, levelFieldN_self, Pi.mul_apply, Units.val_mul, coe_expField,
      Function.comp_apply, Unitary.val_toUnits_apply, mul_assoc, ← Submonoid.coe_mul,
      mul_inv_cancel, OneMemClass.coe_one, mul_one]
  refine ⟨?_, fun c ↦ by rw [hq c, hZ c]⟩
  funext c
  simp only [towerNewCoordC]
  rw [hq c, hZ c, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]

/-- **One level of the growth (131), the arithmetic** (CMP 98 (128)–(131) in the product form):
for `2 ≤ L ≤ λ`, `K₂, e, Λ ≥ 0`, `8 K₂ λ Λ e ≤ L²`, the invariant
`L² y ≤ L² Λ e + 8 K₂ Λ² e²` at the finer level and the one-level bound
`x ≤ λ y + K₂ (2 Λ e)²` give the invariant `L² x ≤ L² (λ Λ) e + 8 K₂ (λ Λ)² e²` and
`x ≤ 2 (λ Λ) e` (`8 λ + 4 L² ≤ 8 λ²` for `λ ≥ L ≥ 2`). -/
theorem growth_le_of_step {L lam Λ K₂ e x y : ℝ} (hL : 2 ≤ L) (hlam : L ≤ lam) (hK₂ : 0 ≤ K₂)
    (he : 0 ≤ e) (hΛ : 0 ≤ Λ) (h1 : 8 * K₂ * (lam * Λ) * e ≤ L ^ 2)
    (hy : L ^ 2 * y ≤ L ^ 2 * Λ * e + 8 * K₂ * Λ ^ 2 * e ^ 2)
    (hx : x ≤ lam * y + K₂ * (2 * Λ * e) ^ 2) :
    L ^ 2 * x ≤ L ^ 2 * (lam * Λ) * e + 8 * K₂ * (lam * Λ) ^ 2 * e ^ 2 ∧
      x ≤ 2 * (lam * Λ) * e := by
  have hlam0 : 0 ≤ lam := by linarith
  have hq : 0 ≤ K₂ * Λ ^ 2 * e ^ 2 := mul_nonneg (mul_nonneg hK₂ (sq_nonneg Λ)) (sq_nonneg e)
  have hA := mul_le_mul_of_nonneg_left hx (sq_nonneg L)
  have hB := mul_le_mul_of_nonneg_left hy hlam0
  have hsq := mul_le_mul hlam hlam (by linarith) hlam0
  have hpos := mul_nonneg hlam0 (by linarith : (0 : ℝ) ≤ lam - 2)
  have hC : (8 * lam + 4 * L ^ 2) * (K₂ * Λ ^ 2 * e ^ 2) ≤ 8 * lam ^ 2 * (K₂ * Λ ^ 2 * e ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [hsq, hpos]) hq
  have first : L ^ 2 * x ≤ L ^ 2 * (lam * Λ) * e + 8 * K₂ * (lam * Λ) ^ 2 * e ^ 2 := by
    linarith [hA, hB, hC]
  have hLΛ : 0 ≤ lam * Λ * e := mul_nonneg (mul_nonneg hlam0 hΛ) he
  have hD := mul_le_mul_of_nonneg_right h1 hLΛ
  have hL2 : (0 : ℝ) < L ^ 2 := by positivity
  refine ⟨first, le_of_mul_le_mul_left ?_ hL2⟩
  linarith [first, hD]

/-- **One level of the closeness (130), the arithmetic** (CMP 98 (130), (132)): for `λ ≥ 2` and
`K₂ ≥ 0`, `y ≤ 2 K₂ Λ² e²` at the finer level and the one-level bound `x ≤ λ y + K₂ (2 Λ e)²`
give `x ≤ 2 K₂ (λ Λ)² e²` (`2 λ + 4 ≤ 2 λ²` for `λ ≥ 2`). -/
theorem closeness_le_of_step {lam Λ K₂ e x y : ℝ} (hlam : 2 ≤ lam) (hK₂ : 0 ≤ K₂)
    (hy : y ≤ 2 * K₂ * Λ ^ 2 * e ^ 2) (hx : x ≤ lam * y + K₂ * (2 * Λ * e) ^ 2) :
    x ≤ 2 * K₂ * (lam * Λ) ^ 2 * e ^ 2 := by
  have hq : 0 ≤ K₂ * Λ ^ 2 * e ^ 2 := mul_nonneg (mul_nonneg hK₂ (sq_nonneg Λ)) (sq_nonneg e)
  have h1 := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ lam)
  have hpos := mul_nonneg (by linarith : (0 : ℝ) ≤ lam - 2) (by linarith : (0 : ℝ) ≤ lam + 1)
  have h2 : (2 * lam + 4) * (K₂ * Λ ^ 2 * e ^ 2) ≤ 2 * lam ^ 2 * (K₂ * Λ ^ 2 * e ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [hpos]) hq
  linarith [h1, h2, hx]

/-- **The product of the level factors is `L^{#s}` times an exponential** (the print's
`e^{O(1)(L^{2j} + ⋯ + L²) η² α₀}` of (130)–(131), uniformly in the depth when `∑ a` is bounded):
for `L > 0` and `a ≥ 0` on `s`, `∏_{l ∈ s} (L + a l) ≤ L^{#s} exp ((∑_{l ∈ s} a l) / L)`
(`1 + t ≤ e^t`). -/
theorem prod_add_le_pow_card_mul_exp {κ : Type*} (s : Finset κ) {L : ℝ} (hL : 0 < L)
    {a : κ → ℝ} (ha : ∀ l ∈ s, 0 ≤ a l) :
    ∏ l ∈ s, (L + a l) ≤ L ^ s.card * Real.exp ((∑ l ∈ s, a l) / L) := by
  calc ∏ l ∈ s, (L + a l) ≤ ∏ l ∈ s, (L * Real.exp (a l / L)) := by
        refine prod_le_prod₀ (fun l hl ↦ by linarith [ha l hl]) fun l _ ↦ ?_
        have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a l / L)) hL.le
        rw [mul_add, mul_div_cancel₀ _ hL.ne', mul_one, add_comm] at h
        exact h
    _ = L ^ s.card * Real.exp ((∑ l ∈ s, a l) / L) := by
        rw [prod_mul_distrib, prod_const, Finset.sum_div, Real.exp_sum]

/-- **The product of the level factors is antitone in its lower end** (the factors are `≥ 1` on
the levels `[j, K)`): for `j ≤ a ≤ b`, `∏_{b ≤ l < K} λ_l ≤ ∏_{a ≤ l < K} λ_l`. -/
theorem prod_Ico_le_prod_Ico_of_one_le {lam : ℕ → ℝ} {j K : ℕ}
    (hlam : ∀ l, j ≤ l → l < K → 1 ≤ lam l) {a b : ℕ} (ha : j ≤ a) (hab : a ≤ b) :
    ∏ l ∈ Ico b K, lam l ≤ ∏ l ∈ Ico a K, lam l :=
  prod_le_prod_of_subset_of_one_le₀ (Ico_subset_Ico_left hab) (fun l hl ↦ by
    obtain ⟨h1, h2⟩ := mem_Ico.1 hl
    linarith [hlam l (by omega) h2]) fun l hl _ ↦ by
    obtain ⟨h1, h2⟩ := mem_Ico.1 hl
    exact hlam l (by omega) h2

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The composite T2-1′ at link-small level backgrounds: the growth (131), with the bridge and
`exp ∘ log = id` at every level** (CMP 98 (127)–(131), (150); AT LINK-SMALL BACKGROUNDS ONLY:
`V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the
plaquette bound (109); the regular-background form is owed).
THE SCALES (extract D l.149: `U₁ = e^{iηA}`, `|A| < α₁`, `η = L^{-K}`): `Z` is the print's `ηA`, `e`
is `ηα₁`, and `Λ_m = L^{K-m} P_m`, `P_m = ∏_{m ≤ l < K} (1 + 2 d C₁′ α_{l+1} / L)`; `L^{K-m}` is the
print's `L^j η / η` and `P_m` is the print's `e^{O(1)(L^{2j} + ⋯ + L²) η² α₀}`. After this rescaling
the bounds are (130), (131), (133) in the print's own supremum norm, and `h1`, `h2` are the print's
conditions on `α₁` ((129), D l.169). WEAKER THAN THE PRINT: every level background is link-small and
its plaquette premise is on the whole level torus; `α_m` is a free premise (the print's is `2 α₀
(L^j η)²`, from Proposition 2) and the bounds are uniform in the depth only when `∑ α_m` is bounded
(`prod_add_le_pow_card_mul_exp`); in (130) the constant is larger than the print's by the fixed
factor `L (L − 1) / 2` when `8 B / r²` is read as the print's `C₁ L²`; the constants depend on `L`
and the algebra (the print: `C₂` depends on `d`).
For the step `S = stepNewAverageUnits F L` with the bundle
`IsStepChartAt` and `0 ≤ C₁′`, `2 ≤ L`, `M₀ ≤ N`, a level `j` such that the new averages of `U`
are its averages on the levels `m ≥ j` (`h0`: the conclusion of
`towerNewAverageUnits_toUnits_of_loops`, which `exists_norm_towerNewCoordC_le` supplies from the
loop bound), backgrounds as above whose plaquettes are within `α_m ≥ 0` of `1`, a radius `ρ₁` on
which `log ∘ exp = id`, and a field `Z` with `‖Z‖ ≤ e`, `‖Z‖ < ρ₁`,
`8 (8 B / r²) Λ_j e ≤ L²` and `2 Λ_{j+1} e ≤ r / 4`: at every level `m ∈ [j, K]` the continued
chart `z_m = towerNewCoordC F U m Z` is one step at the level background read at `z_{m+1}` (the
bridge (150), for `m < K`), `log` inverts `exp` at the values of level `m` (the induction keeps
them in the ball of (s1′)), `L² ‖z_m‖ ≤ L² Λ_m e + 8 (8 B / r²) Λ_m² e²` and
`‖z_m‖ ≤ 2 Λ_m e`. -/
theorem norm_towerNewCoordC_le
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L)
    {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {e : ℝ} (hZ : ‖Z‖ ≤ e)
    (hZρ : ‖Z‖ < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) :
    (m < K → towerNewCoordC F U m Z = stepChartAt (stepNewAverageUnits F L) (towerSize L N m)
      (Y (m + 1)) (towerNewCoordC F U (m + 1) Z)) ∧
    (∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      exp (localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
          (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
        (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
          (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A)) ∧
    (L : ℝ) ^ 2 * ‖towerNewCoordC F U m Z‖ ≤
      (L : ℝ) ^ 2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e +
        8 * (8 * B / r ^ 2) *
          (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) ^ 2 * e ^ 2 ∧
    ‖towerNewCoordC F U m Z‖ ≤
      2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ,
      lam = fun l ↦ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := ⟨_, rfl⟩
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le N hN)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have he0 : 0 ≤ e := (norm_nonneg _).trans hZ
  have hlamL : ∀ l, j ≤ l → l < K → (L : ℝ) ≤ lam l := fun l hjl hlK ↦ by
    simp only [hlam]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg hC (hY (l + 1) (by omega) (by omega)).2.2.2.1))
  have hlam1 : ∀ l, j ≤ l → l < K → 1 ≤ lam l := fun l hjl hlK ↦ by
    linarith [hlamL l hjl hlK]
  have h1' : 8 * (8 * B / r ^ 2) * (∏ l ∈ Ico j K, lam l) * e ≤ (L : ℝ) ^ 2 := by
    simp only [hlam]
    exact h1
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, lam l) * e ≤ r / 4 := by
    simp only [hlam]
    exact h2
  have key : ∀ m, j ≤ m → m ≤ K →
      (m < K → towerNewCoordC F U m Z = stepChartAt (stepNewAverageUnits F L) (towerSize L N m)
        (Y (m + 1)) (towerNewCoordC F U (m + 1) Z)) ∧
      (∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        exp (localLog ℂ A
          ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
          (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A)) ∧
      (L : ℝ) ^ 2 * ‖towerNewCoordC F U m Z‖ ≤
        (L : ℝ) ^ 2 * (∏ l ∈ Ico m K, lam l) * e +
          8 * (8 * B / r ^ 2) * (∏ l ∈ Ico m K, lam l) ^ 2 * e ^ 2 ∧
      ‖towerNewCoordC F U m Z‖ ≤ 2 * (∏ l ∈ Ico m K, lam l) * e := by
    intro m hjm hmK
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _
      obtain ⟨hzK, hexpK⟩ := towerNewCoordC_self_of_localLog F U (Z := Z) fun l ↦ hρ₁ _ (by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact (norm_le_pi_norm Z l).trans_lt hZρ)
      refine ⟨fun h ↦ absurd h (lt_irrefl K), hexpK, ?_, ?_⟩
      · simp only [hzK, Ico_self, prod_empty, one_pow, mul_one]
        have h3 := mul_le_mul_of_nonneg_left hZ (sq_nonneg (L : ℝ))
        have h4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂) (sq_nonneg e)
        linarith
      · simp only [hzK, Ico_self, prod_empty, mul_one]
        linarith
    | of_succ m hmK ih =>
      intro hjm
      obtain ⟨-, hexp1, hy, hy'⟩ := ih (by omega)
      obtain ⟨hYm, hYh, hYr, hα, hp⟩ := hY (m + 1) (by omega) hmK
      have hM : M₀ ≤ towerSize L N m := hN.trans (by
        rw [towerSize_eq]
        exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
      have h0' : ∀ i, m ≤ i → i ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) i =
          Unitary.toUnits ∘ levelFieldN A L N K U i := fun i hi hiK ↦ h0 i (by omega) hiK
      have hbr := towerNewCoordC_eq_stepChartAt_of_lt F U hmK hYm h0' Z hexp1
      have hΛs : ∏ l ∈ Ico m K, lam l = lam m * ∏ l ∈ Ico (m + 1) K, lam l :=
        prod_eq_prod_Ico_succ_bot hmK lam
      have hΛ0 : 0 ≤ ∏ l ∈ Ico (m + 1) K, lam l := prod_nonneg fun l hl ↦ by
        obtain ⟨hl1, hl2⟩ := mem_Ico.1 hl
        linarith [hlam1 l (by omega) hl2]
      have hx : 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e ≤ r / 4 := by
        have h5 := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j + 1) (b := m + 1) (by omega)
          (by omega)
        have h6 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0
        linarith
      have hz : towerNewCoordC F U (m + 1) Z ∈ ball 0 r :=
        mem_ball_zero_iff.2 (by linarith)
      have hexp0 : ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
          exp (localLog ℂ A
            ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
              (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
            (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
              (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A) := fun c ↦ by
        rw [towerNewAverageUnits_mul_inv_eq_stepNewAverageUnits_of_lt F U hmK hYm h0' Z hexp1 c]
        exact hS.exp_localLog (towerSize L N m) hM (Y (m + 1)) hYh hYr _ hz c
      have hstep := norm_apply_le_of_lineSumKernelBound hr
        (hS.analyticOnNhd (towerSize L N m) hM (Y (m + 1)) hYh hYr)
        (hS.norm_le (towerSize L N m) hM (Y (m + 1)) hYh hYr)
        (stepChartAt_zero_right _ (towerSize L N m) (Y (m + 1))) (mul_nonneg hC hα)
        (fun w c ↦ hS.norm_fderiv_le (towerSize L N m) hM (Y (m + 1)) hYh hYr c (α (m + 1)) hα
          (fun p _ ↦ hp p) w) hy' hx
      have hlm : (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (m + 1)) = lam m := by
        simp only [hlam]
      rw [hlm] at hstep
      have hxm : ‖towerNewCoordC F U m Z‖ ≤ lam m * ‖towerNewCoordC F U (m + 1) Z‖ +
          8 * B / r ^ 2 * (2 * (∏ l ∈ Ico (m + 1) K, lam l) * e) ^ 2 :=
        (congrArg (fun x ↦ ‖x‖) hbr).trans_le hstep
      have hmono := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j) (b := m) le_rfl hjm
      have h1m : 8 * (8 * B / r ^ 2) * (lam m * ∏ l ∈ Ico (m + 1) K, lam l) * e ≤
          (L : ℝ) ^ 2 := by
        rw [← hΛs]
        have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂)) he0
        linarith
      obtain ⟨g1, g2⟩ := growth_le_of_step hL2 (hlamL m hjm hmK) hK₂ he0 hΛ0 h1m hy hxm
      rw [hΛs]
      exact ⟨fun _ ↦ hbr, hexp0, g1, g2⟩
  have hk := key m hjm hmK
  subst hlam
  exact hk

/-- **The composite T2-1′ at link-small level backgrounds: the closeness (130), and (133) at the
coarsest level** (CMP 98 (130), (132)–(133), (150); AT LINK-SMALL BACKGROUNDS ONLY:
`V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the
plaquette bound (109); the regular-background form is owed).
THE SCALES (extract D l.149: `U₁ = e^{iηA}`, `|A| < α₁`, `η = L^{-K}`): `Z` is the print's `ηA`, `e`
is `ηα₁`, and `Λ_m = L^{K-m} P_m`, `P_m = ∏_{m ≤ l < K} (1 + 2 d C₁′ α_{l+1} / L)`; `L^{K-m}` is the
print's `L^j η / η` and `P_m` is the print's `e^{O(1)(L^{2j} + ⋯ + L²) η² α₀}`. After this rescaling
the bounds are (130), (131), (133) in the print's own supremum norm, and `h1`, `h2` are the print's
conditions on `α₁` ((129), D l.169). WEAKER THAN THE PRINT: every level background is link-small and
its plaquette premise is on the whole level torus; `α_m` is a free premise (the print's is `2 α₀
(L^j η)²`, from Proposition 2) and the bounds are uniform in the depth only when `∑ α_m` is bounded
(`prod_add_le_pow_card_mul_exp`); in (130) the constant is larger than the print's by the fixed
factor `L (L − 1) / 2` when `8 B / r²` is read as the print's `C₁ L²`; the constants depend on `L`
and the algebra (the print: `C₂` depends on `d`).
Under the premises of `norm_towerNewCoordC_le`, for a chain `b` of the
level linear parts (`b_K = Z` and `b_m = T_m′(0) b_{m+1}` for `j ≤ m < K`, `T_m` the step at the
background of level `m + 1`; the chain is determined by `Z`: it is the print's `Q_j(U₀) A` of
(130)), every level `m ∈ [j, K]` has `‖z_m − b_m‖ ≤ 2 (8 B / r²) Λ_m² e²`; at `m = j = 0` this is
(133), `|Q_k(U₀, ηA) − Q_k(U₀) A| < C₂ α₁²`. -/
theorem norm_towerNewCoordC_sub_le
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L)
    {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {e : ℝ} (hZ : ‖Z‖ ≤ e)
    (hZρ : ‖Z‖ < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    (b : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (hbK : b K = Z)
    (hb : ∀ m, j ≤ m → m < K → b m =
      fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1))) 0
        (b (m + 1)))
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) :
    ‖towerNewCoordC F U m Z - b m‖ ≤ 2 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) ^ 2 * e ^ 2 := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ,
      lam = fun l ↦ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := ⟨_, rfl⟩
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le N hN)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlamL : ∀ l, j ≤ l → l < K → (L : ℝ) ≤ lam l := fun l hjl hlK ↦ by
    simp only [hlam]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg hC (hY (l + 1) (by omega) (by omega)).2.2.2.1))
  have hlam1 : ∀ l, j ≤ l → l < K → 1 ≤ lam l := fun l hjl hlK ↦ by
    linarith [hlamL l hjl hlK]
  have he0 : 0 ≤ e := (norm_nonneg _).trans hZ
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, lam l) * e ≤ r / 4 := by
    simp only [hlam]
    exact h2
  have key : ∀ m, j ≤ m → m ≤ K →
      ‖towerNewCoordC F U m Z - b m‖ ≤
        2 * (8 * B / r ^ 2) * (∏ l ∈ Ico m K, lam l) ^ 2 * e ^ 2 := by
    intro m hjm hmK
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _
      rw [(towerNewCoordC_self_of_localLog F U (Z := Z) fun l ↦ hρ₁ _ (by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact (norm_le_pi_norm Z l).trans_lt hZρ)).1, hbK, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK₂) (sq_nonneg _)) (sq_nonneg e)
    | of_succ m hmK ih =>
      intro hjm
      have ihm := ih (by omega)
      have hbr := (hS.norm_towerNewCoordC_le hC hL hN U h0 Y α hY hρ₁ hZ hZρ h1 h2 hjm
        hmK.le).1 hmK
      have hgr := (hS.norm_towerNewCoordC_le hC hL hN U h0 Y α hY hρ₁ hZ hZρ h1 h2
        (m := m + 1) (by omega) hmK).2.2.2
      obtain ⟨-, hYh, hYr, hα, hp⟩ := hY (m + 1) (by omega) hmK
      have hM : M₀ ≤ towerSize L N m := hN.trans (by
        rw [towerSize_eq]
        exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
      have hy' : ‖towerNewCoordC F U (m + 1) Z‖ ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e := by
        simp only [hlam]
        exact hgr
      have hx : 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e ≤ r / 4 := by
        have h5 := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j + 1) (b := m + 1) (by omega)
          (by omega)
        have h6 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0
        linarith
      have hstep :=
        hS.norm_stepChartAt_sub_fderiv_le hC hM hYh hYr hα hp (b := b (m + 1)) hy' hx
      have hlm : (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (m + 1)) = lam m := by
        simp only [hlam]
      have hxm : ‖towerNewCoordC F U m Z - b m‖ ≤
          lam m * ‖towerNewCoordC F U (m + 1) Z - b (m + 1)‖ +
            8 * B / r ^ 2 * (2 * (∏ l ∈ Ico (m + 1) K, lam l) * e) ^ 2 := by
        rw [hbr, hb m hjm hmK, ← hlm]
        exact hstep
      rw [prod_eq_prod_Ico_succ_bot hmK lam]
      exact closeness_le_of_step (by linarith [hlamL m hjm hmK]) hK₂ ihm hxm
  have hk := key m hjm hmK
  subst hlam
  exact hk

end IsStepChartAt

variable (A) in
/-- **The composite T2-1′ for the step of (0.4), constants before the threshold and the torus**
(CMP 98 (127)–(133), (150), on the print's contours `contourFamily`, CMP 109 (0.4); AT
LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds
are all `V₀` with the plaquette bound (109); the regular-background form is owed).
THE SCALES (extract D l.149: `U₁ = e^{iηA}`, `|A| < α₁`, `η = L^{-K}`): `Z` is the print's `ηA`, `e`
is `ηα₁`, and `Λ_m = L^{K-m} P_m`, `P_m = ∏_{m ≤ l < K} (1 + 2 d C₁′ α_{l+1} / L)`; `L^{K-m}` is the
print's `L^j η / η` and `P_m` is the print's `e^{O(1)(L^{2j} + ⋯ + L²) η² α₀}`. After this rescaling
the bounds are (130), (131), (133) in the print's own supremum norm, and `h1`, `h2` are the print's
conditions on `α₁` ((129), D l.169). WEAKER THAN THE PRINT: every level background is link-small and
its plaquette premise is on the whole level torus; `α_m` is a free premise (the print's is `2 α₀
(L^j η)²`, from Proposition 2) and the bounds are uniform in the depth only when `∑ α_m` is bounded
(`prod_add_le_pow_card_mul_exp`); in (130) the constant is larger than the print's by the fixed
factor `L (L − 1) / 2` when `8 B / r²` is read as the print's `C₁ L²`; the constants depend on `L`
and the algebra (the print: `C₂` depends on `d`).
As `IsStepChartAt.norm_towerNewCoordC_le`; the constants `r`, `B`, `r₀`, `C₁′`, `ρ₁`
depend on `d`, `L` and the algebra `A` (a READING of "depend on d and L only", extract D l.325);
the coarse side is `N ≥ M₀ ≥ 4` with `2 (R + 1) ≤ L M₀`; `C₁′` stands for the print's `C₁′ L³`.
BINDERS: `r, B, r₀, C₁′, ρ₁` are chosen first, then the threshold `M₀`, the torus `N` and the
depth `K`, the background `U`, the loop ball `ρ`, the level `j`, the level backgrounds `Y`, `α`,
the field `Z` and its bound `e`: the constants do not depend on `M₀`, `N`, `K`, `U` or `Z`. For
`2 ≤ L` and finite-dimensional `A`: whenever the loops of `U` read by the levels `j ≤ i < K` are
within a ball `ρ` on which `log` is `i` times the argument (`towerNewAverageUnits_toUnits_of_loops`
gives the averages of the background), the level backgrounds are as in
`IsStepChartAt.norm_towerNewCoordC_le` and `‖Z‖ ≤ e`, `‖Z‖ < ρ₁`, `8 (8 B / r²) Λ_j e ≤ L²`,
`2 Λ_{j+1} e ≤ r / 4`, then at every level `m ∈ [j, K]` the bridge (150) holds (for `m < K`),
`‖z_m‖ ≤ 2 Λ_m e` ((131)), and `‖z_m − b_m‖ ≤ 2 (8 B / r²) Λ_m² e²` for every chain `b` of the
level linear parts ((130), (133)). -/
theorem exists_norm_towerNewCoordC_le [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ r₀ > 0, ∃ C₁' ≥ 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ρ : ℝ), 0 < ρ →
      (∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) →
      ∀ j : ℕ, (∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) →
      ∀ (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ),
      (∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
        fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m) →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (e : ℝ), ‖Z‖ ≤ e → ‖Z‖ < ρ₁ →
      8 * (8 * B / r ^ 2) *
        (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
        r / 4 →
      ∀ m, j ≤ m → m ≤ K →
        (m < K → towerNewCoordC contourFamily U m Z =
          stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m) (Y (m + 1))
            (towerNewCoordC contourFamily U (m + 1) Z)) ∧
        ‖towerNewCoordC contourFamily U m Z‖ ≤
          2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ∧
        ∀ b : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A, b K = Z →
          (∀ m', j ≤ m' → m' < K → b m' =
            fderiv ℂ (stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m')
              (Y (m' + 1))) 0 (b (m' + 1))) →
          ‖towerNewCoordC contourFamily U m Z - b m‖ ≤ 2 * (8 * B / r ^ 2) *
            (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) ^ 2 *
              e ^ 2 := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', H⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  refine ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', ρ₁, hρ₁, fun M₀ hM₀ hM₀4 N K _ hN U ρ hρ harg j
    hloops Y α hY Z e hZ hZρ h1 h2 m hjm hmK ↦ ?_⟩
  have h0 := towerNewAverageUnits_toUnits_of_loops contourFamily U hρ harg hloops
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  have hS := H M₀ hM₀ hM₀4
  have g := hS.norm_towerNewCoordC_le hC₁' hL hN U h0 Y α hY hlog' hZ hZρ h1 h2 hjm hmK
  exact ⟨g.1, g.2.2.2, fun b hbK hb ↦
    hS.norm_towerNewCoordC_sub_le hC₁' hL hN U h0 Y α hY hlog' hZ hZρ h1 h2 b hbK hb hjm hmK⟩

end LatticeGauge
