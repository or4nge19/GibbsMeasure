/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeFactorOrder
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LinkChartRemainder
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegionActionGaugeIdentity

/-!
# The equations for the gauge transformation `u′`

T. Bałaban, *Spaces of regular gauge field configurations on a lattice and gauge fixing
conditions*, CMP 99 (1985), 75, Sect. D, (1.79)–(1.85) (PDF p. 90).

* `LargeField.exists_isAveragedGaugeConstraint_iff_localLog_eq_zero`: **(1.79) ⇔ (1.78)**: there
  is `δ > 0`, depending on the matrix size only, such that when `u₁` satisfies (1.29) and the
  quotients `ũ^j = ṽ^j (ũ₁^j)⁻¹` are within `δ` of `1` on `Λ_j`, a gauge transformation `v`
  satisfies (1.29) iff `Q′_j = (1/i) log ũ^j = 0` on `Λ_j` for every `j` (log is injective near
  `1`). At `v = u′ u₁` this is (1.78) ⇔ (1.79) in the order of the print; at `v = u₁ u′` in the
  order of the composite that (1.81) reads (`ChartGaugeFactorOrder`).
* `coe_gaugeTransform_expGaugeC`: **(1.81) at a unitary background**: the gauge transform by
  `u′⁻¹ = e^{-iλ}` of the link variable `e^{iZ(b)} U(b)` is
  `e^{-iλ(b₋)} e^{iZ(b)} e^{iλ(b₋) + i(D_U λ)(b)} U(b)` (`conjExp`, `covariantDiffC`).
* `exists_norm_localLog_gaugeTransform_expGaugeC_sub_le`: **the corrected (1.84)–(1.85) on the
  lattice**: `(iη)⁻¹ log` of the relative link of `(e^{iηA} U)^{u′⁻¹}` is
  `Ad(e^{-iλ(b₋)}) A(b) + g(λ(b₋)) v + η 𝔉₂` with `v = η⁻¹ (D_U λ)(b)` and
  `‖𝔉₂‖ ≤ C (‖A(b)‖ ‖v‖ + ‖v‖²)`, with `ρ` and `C` depending on the algebra only (uniform in the
  background, the spacing, the volume and the fields), from `exists_norm_linkChart_remainder_le`;
  the printed (1.85) without `‖v‖²` is false (`not_exists_norm_linkChart_sub_le`).
* `mul_expGaugeC`, `norm_covariantDiffC_conj_le`: **the bridge at the level of the generator**,
  for every `λ` with values in the algebra (the complexified `λ` of (1.102) included):
  `u₁ e^{iλ} = e^{iλ″} u₁` with `λ″ = u₁ λ u₁⁻¹`, so `Q′(u₁, λ)` at the composite `u₁ u′` of
  (1.81) is `Q′(u₁, λ″)` at the composite `u′ u₁` of the print; `‖λ″‖ = ‖λ‖` and
  `‖(D_U λ″)(b)‖ ≤ ‖(D_U λ)(b)‖ + 2 g₁ ‖λ(b₊)‖`, `g₁` the gradient of `u₁` at `U`.
-/

@[expose] public section

open Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### The link variable of the transformed field -/

section Link

variable {ι A : Type*} [CStarAlgebra A]

/-- **CMP 99a (1.81) at a unitary background `U`**: the gauge transform by `u′⁻¹`, `u′ = e^{iλ}`,
of the field `e^{iZ(b)} U(b)` is, on the link `b`,
`e^{-iλ(b₋)} e^{iZ(b)} e^{i(λ(b₋) + (D_U λ)(b))} U(b)`, where
`λ(b₋) + (D_U λ)(b) = U(b) λ(b₊) U(b)⋆` (`covariantDiffC`). -/
theorem coe_gaugeTransform_expGaugeC {X : Type*} [AddCommGroup X] (e : ι → X)
    (U : LatticeLink X ι → unitary A) (Z : LatticeLink X ι → A) (lam : X → A)
    (l : LatticeLink X ι) :
    ((gaugeTransform LatticeLink.site (LatticeLink.target e) (expGaugeC lam)⁻¹
        (fun b ↦ expUnit (I • Z b) * Unitary.toUnits (U b)) l : Aˣ) : A) =
      conjExp (-lam l.site) (Z l) (-(lam l.site + covariantDiffC e U lam l)) * (U l : A) := by
  have hD : -(lam l.site + covariantDiffC e U lam l) =
      (U l : A) * -lam (l.target e) * star (U l : A) := by
    rw [covariantDiffC_apply, mul_neg, neg_mul]
    abel
  rw [hD, conjExp_mul_coe_unitary]
  simp only [gaugeTransform_apply, Pi.inv_apply, inv_inv, expGaugeC, Units.val_mul,
    coe_expUnit_inv, coe_expUnit, Unitary.val_toUnits_apply, smul_neg, neg_neg]

/-- **The corrected CMP 99a (1.84)–(1.85) on the lattice**: there are `ρ > 0` and `C ≥ 0`,
depending on `A` only, such that at every spacing `η > 0`, on every graph, at every unitary
background `U`, for `‖λ(b₋)‖ ≤ ρ`, `‖(D_U λ)(b)‖ ≤ ρ` and `η ‖A(b)‖ ≤ ρ`, the chart
`(iη)⁻¹ log` of the relative link `(e^{iηA} U)^{u′⁻¹}(b) U(b)⋆`, `u′ = e^{iλ}`, is
`e^{-iλ(b₋)} A(b) e^{iλ(b₋)} + g(λ(b₋)) v` up to `η C (‖A(b)‖ ‖v‖ + ‖v‖²)`, `v = η⁻¹ (D_U λ)(b)`,
`g(λ) = D_h linkChart (-λ) 0 (-(λ + h))` at `h = 0` ((1.82)). -/
theorem exists_norm_localLog_gaugeTransform_expGaugeC_sub_le : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ η : ℝ, 0 < η → ∀ {ι X : Type*} [AddCommGroup X] (e : ι → X)
      (U : LatticeLink X ι → unitary A) (a : LatticeLink X ι → A) (lam : X → A)
      (l : LatticeLink X ι),
      ‖lam l.site‖ ≤ ρ → ‖covariantDiffC e U lam l‖ ≤ ρ → η * ‖a l‖ ≤ ρ →
      ‖(η : ℂ)⁻¹ • -(I • localLog ℂ A
            (((gaugeTransform LatticeLink.site (LatticeLink.target e) (expGaugeC lam)⁻¹
              (fun b ↦ expUnit (I • ((η : ℂ) • a b)) * Unitary.toUnits (U b)) l : Aˣ) : A) *
              star (U l : A))) -
          exp (-(I • lam l.site)) * a l * exp (I • lam l.site) -
          fderiv ℂ (fun h ↦ linkChart (-lam l.site) 0 (-(lam l.site + h))) 0
            ((η : ℂ)⁻¹ • covariantDiffC e U lam l)‖ ≤
        η * (C * (‖a l‖ * ‖(η : ℂ)⁻¹ • covariantDiffC e U lam l‖ +
          ‖(η : ℂ)⁻¹ • covariantDiffC e U lam l‖ ^ 2)) := by
  obtain ⟨ρ, hρ, C, hC, h⟩ := exists_norm_linkChart_remainder_le (A := A)
  refine ⟨ρ, hρ, C, hC, ?_⟩
  intro η hη ι X _ e U a lam l hl hD ha
  have hη0 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  have hv : η * ‖(η : ℂ)⁻¹ • covariantDiffC e U lam l‖ = ‖covariantDiffC e U lam l‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, ← mul_assoc,
      mul_inv_cancel₀ hη.ne', one_mul]
  have key := h η hη (lam l.site) ((η : ℂ)⁻¹ • covariantDiffC e U lam l) (a l) hl
    (by rw [hv]; exact hD) ha
  rw [smul_inv_smul₀ hη0] at key
  have hrel : ((gaugeTransform LatticeLink.site (LatticeLink.target e) (expGaugeC lam)⁻¹
      (fun b ↦ expUnit (I • ((η : ℂ) • a b)) * Unitary.toUnits (U b)) l : Aˣ) : A) *
      star (U l : A) =
        conjExp (-lam l.site) ((η : ℂ) • a l) (-(lam l.site + covariantDiffC e U lam l)) := by
    rw [coe_gaugeTransform_expGaugeC e U (fun b ↦ (η : ℂ) • a b) lam l, mul_assoc,
      Unitary.mul_star_self_of_mem (U l).2, mul_one]
  rw [hrel]
  exact key

/-- **The bridge at the level of the generator** (CMP 99a (1.77), (1.79)): for every generator
`λ` with values in the algebra, `u₁ e^{iλ} = e^{iλ″} u₁` with `λ″ = u₁ λ u₁⁻¹`; the constraint
function `Q′(u₁, λ)` of the composite `u₁ u′` that (1.81) reads is `Q′(u₁, λ″)` of the composite
`u′ u₁` of the print. -/
theorem mul_expGaugeC {X : Type*} (u₁ : X → Aˣ) (lam : X → A) :
    u₁ * expGaugeC lam =
      expGaugeC (fun x ↦ (u₁ x : A) * lam x * (((u₁ x)⁻¹ : Aˣ) : A)) * u₁ := by
  rw [← conj_expGaugeC u₁ lam, MulAut.conj_apply, inv_mul_cancel_right]

/-- **The covariant difference of the conjugated generator** (CMP 98 (165); CMP 99a (1.77),
(1.102), (1.109)): at a unitary background `U`, for `u₁` contractive both ways with gradient
`g₁` at `U` (the first form of `GaugeGradientLE`) and every generator `λ` with values in the
algebra, `‖(D_U (u₁ λ u₁⁻¹))(b)‖ ≤ ‖(D_U λ)(b)‖ + 2 g₁ ‖λ(b₊)‖`. -/
theorem norm_covariantDiffC_conj_le {X : Type*} [AddCommGroup X] (e : ι → X)
    (U : LatticeLink X ι → unitary A) {u₁ : X → Aˣ} (lam : X → A) {g₁ : ℝ}
    (hu₁ : ∀ x, ‖((u₁ x : Aˣ) : A)‖ ≤ 1 ∧ ‖(((u₁ x)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (h₁ : GaugeGradientLE e (Unitary.toUnits ∘ U) u₁ g₁) (l : LatticeLink X ι) :
    ‖covariantDiffC e U (fun x ↦ (u₁ x : A) * lam x * (((u₁ x)⁻¹ : Aˣ) : A)) l‖ ≤
      ‖covariantDiffC e U lam l‖ + 2 * g₁ * ‖lam (l.target e)‖ := by
  have h4 : ∀ a b c d : A, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖d‖ ≤ 1 → ‖a * b * c * d‖ ≤ 1 :=
    fun a b c d ha hb hc hd ↦ (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      hd).trans ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hc).trans
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans ha)))))
  obtain ⟨hD, -⟩ := h₁ l
  have hV := norm_toUnits_le_one U l
  have hu := hu₁ l.site
  have hw := hu₁ (l.target e)
  have hstar : ((((Unitary.toUnits ∘ U) l)⁻¹ : Aˣ) : A) = star (U l : A) :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [Function.comp_apply, Unitary.val_toUnits_apply]
      exact Unitary.coe_mul_star_self (U l))
  have hval : (((Unitary.toUnits ∘ U) l : Aˣ) : A) = (U l : A) := by
    rw [Function.comp_apply, Unitary.val_toUnits_apply]
  rw [covariantDiffC_apply, covariantDiffC_apply, ← hstar, ← hval]
  generalize u₁ l.site = u at hu hD ⊢
  generalize u₁ (l.target e) = w at hw hD ⊢
  generalize (Unitary.toUnits ∘ U) l = V at hV hD ⊢
  generalize lam l.site = x
  generalize lam (l.target e) = y
  have e₁ : (V : A) * ((w : A) * y * ((w⁻¹ : Aˣ) : A)) * ((V⁻¹ : Aˣ) : A) -
      (u : A) * x * ((u⁻¹ : Aˣ) : A) =
      (u : A) * (((u⁻¹ * V * w * V⁻¹ : Aˣ) : A) * ((V : A) * y * ((V⁻¹ : Aˣ) : A)) *
        (((u⁻¹ * V * w * V⁻¹)⁻¹ : Aˣ) : A) - x) * ((u⁻¹ : Aˣ) : A) := by
    rw [show (u⁻¹ * V * w * V⁻¹)⁻¹ = V * w⁻¹ * V⁻¹ * u by group]
    simp only [Units.val_mul, mul_sub, sub_mul, mul_assoc, Units.mul_inv, mul_one,
      Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]
  have hY : ‖(V : A) * y * ((V⁻¹ : Aˣ) : A)‖ = ‖y‖ := norm_units_conj_eq hV y
  have hDinv : ‖(((u⁻¹ * V * w * V⁻¹)⁻¹ : Aˣ) : A)‖ ≤ 1 := by
    rw [show (u⁻¹ * V * w * V⁻¹)⁻¹ = V * w⁻¹ * V⁻¹ * u by group, Units.val_mul, Units.val_mul,
      Units.val_mul]
    exact h4 _ _ _ _ hV.1 hw.2 hV.2 hu.1
  have hcomm : ‖((u⁻¹ * V * w * V⁻¹ : Aˣ) : A) * ((V : A) * y * ((V⁻¹ : Aˣ) : A)) *
      (((u⁻¹ * V * w * V⁻¹)⁻¹ : Aˣ) : A) - (V : A) * y * ((V⁻¹ : Aˣ) : A)‖ ≤
        2 * g₁ * ‖y‖ := by
    generalize u⁻¹ * V * w * V⁻¹ = D at hD hDinv ⊢
    generalize (V : A) * y * ((V⁻¹ : Aˣ) : A) = Y at hY ⊢
    have e : (D : A) * Y * ((D⁻¹ : Aˣ) : A) - Y =
        (((D : A) - 1) * Y - Y * ((D : A) - 1)) * ((D⁻¹ : Aˣ) : A) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, Units.mul_inv]
      abel
    rw [e]
    calc _ ≤ ‖((D : A) - 1) * Y - Y * ((D : A) - 1)‖ * ‖((D⁻¹ : Aˣ) : A)‖ := norm_mul_le _ _
      _ ≤ ‖((D : A) - 1) * Y - Y * ((D : A) - 1)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) hDinv
      _ ≤ ‖(D : A) - 1‖ * ‖Y‖ + ‖Y‖ * ‖(D : A) - 1‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 2 * g₁ * ‖y‖ := by
          rw [hY, mul_comm ‖y‖]
          linarith [mul_le_mul_of_nonneg_right hD (norm_nonneg y)]
  rw [e₁, norm_units_conj_eq hu]
  calc _ = ‖((V : A) * y * ((V⁻¹ : Aˣ) : A) - x) +
        (((u⁻¹ * V * w * V⁻¹ : Aˣ) : A) * ((V : A) * y * ((V⁻¹ : Aˣ) : A)) *
          (((u⁻¹ * V * w * V⁻¹)⁻¹ : Aˣ) : A) - (V : A) * y * ((V⁻¹ : Aˣ) : A))‖ := by
        congr 1
        abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl hcomm)

end Link

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-! ### (1.79) -/

section Log

/-- **CMP 99a (1.79) ⇔ (1.78)** (p. 90): there is `δ > 0`, depending on `n` only, such that in
every dimension, for every torus, depth, domain sequence, background `U₀` and contour choice, when
`u₁` satisfies the constraints (1.29) and the quotients `ṽ^j (ũ₁^j)⁻¹` are within `δ` of `1` on
`Λ_j`, a gauge transformation `v` satisfies (1.29) iff `Q′_j = (1/i) log (ṽ^j (ũ₁^j)⁻¹) = 0`
on `Λ_j`, `j = 0, …, k`. At `v = e^{iλ} u₁` this is `Q′(u₁, λ) = 0` (the order of the print); at
`v = u₁ e^{iλ}` the order of the composite (1.81) reads. -/
theorem exists_isAveragedGaugeConstraint_iff_localLog_eq_zero :
    ∃ δ > 0, ∀ {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}
      (F : (ι → ℤ) → Finset (List (ι × Bool)))
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (U₀ : LevelField ι n L N K)
      (u₁ v : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ),
      IsAveragedGaugeConstraint F Ω U₀ u₁ →
      (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
        ‖((finestGaugeTransformAverage F L N K (finestBackground L N U₀) i v y *
          (finestGaugeTransformAverage F L N K (finestBackground L N U₀) i u₁ y)⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < δ) →
      (IsAveragedGaugeConstraint F Ω U₀ v ↔ ∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
        -(I • localLog ℂ (Matrix n n ℂ)
          ((finestGaugeTransformAverage F L N K (finestBackground L N U₀) i v y *
            (finestGaugeTransformAverage F L N K (finestBackground L N U₀) i u₁ y)⁻¹ :
              (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) = 0) := by
  obtain ⟨δ, hδ, hexp⟩ :=
    Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ (Matrix n n ℂ)).2.2.2.2
  refine ⟨δ, hδ, ?_⟩
  intro ι _ _ L N K F Ω U₀ u₁ v h₁ hsmall
  rw [h₁.iff_forall_mul_inv_eq_one F v]
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ forall_congr' fun y ↦
    forall_congr' fun hy ↦ ?_
  have hb := hexp _ (mem_ball_iff_norm.2 (hsmall i hi y hy))
  rw [← Units.val_eq_one]
  constructor
  · intro h
    rw [h, (localLog_spec ℂ (Matrix n n ℂ)).2.1, smul_zero, neg_zero]
  · intro h
    have h0 := (smul_eq_zero.1 (neg_eq_zero.1 h)).resolve_left I_ne_zero
    rw [← hb, h0, NormedSpace.exp_zero]

end Log

end LargeField

end LatticeGauge
