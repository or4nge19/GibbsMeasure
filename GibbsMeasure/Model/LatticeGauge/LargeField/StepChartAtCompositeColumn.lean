/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeDeriv

/-!
# The composite T2-5′ at link-small level backgrounds, in column form (CMP 98 (149), (153)–(156))

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (149), (153)–(156) (extract D l.329, l.355–375): the induction of
Proposition 5 along the levels of the continued chart `towerNewCoordC` of the new averages of (0.4),
in the column form of `StepChartColumn` (at the flat background) with the level
factors `λ_m = L + 2 d C₁′ α_{m+1}`: the derivative of the composite at the field minus its
derivative at `0` (the derivative of the remainder `C_j`) is bounded in the column norm by
`C₃ Λ_m e` times the column norm of the linear part. NOT STATED HERE: the print's entrywise form
(157) (extract D l.379, `|δC_k/δA_b (U₀, A, c)| ≤ C₃ |A|`) and its use on the scale `η` in CMP 102b
(72); the column form is the alternative of `StepChartColumn` (the column sums of (149), extract D
l.329).

* `column_le_of_step` — one level of the induction, the arithmetic (CMP 98 (154)–(155)).
* `IsStepChartAt.sum_norm_fderiv_towerNewCoordC_le` — **the composite T2-5′ in column form**.
* `exists_sum_norm_fderiv_towerNewCoordC_le` — the instance at the step of (0.4), constants before
  the threshold and the torus.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **One level of the column bound (149), the arithmetic** (CMP 98 (154)–(155) in the column form):
for `2 ≤ L ≤ λ`, `L_d > 0`, `d, K₂, e, Λ, μ, W ≥ 0`, `C₃ = 16 d K₂ L_d / L²` with `C₃ Λ e ≤ 1`, the
invariants `a′ ≤ μ W`, `d′ ≤ C₃ (Λ e) (μ W)` at the finer level and the one-level bounds
`a ≤ L_d⁻¹ λ a′` (the linear part) and `d ≤ 2 d K₂ (2 Λ e) (a′ + d′) + L_d⁻¹ λ d′` (Column, T2-5
for one level) give `a ≤ (L_d⁻¹ λ μ) W` and `d ≤ C₃ (λ Λ e) (L_d⁻¹ λ μ W)`
(`8 d K₂ ≤ C₃ L_d⁻¹ λ (λ − 1)`, as `L² ≤ 2 λ (λ − 1)`: the condition (155) with `C₃ = 6 C₁″`). -/
theorem column_le_of_step {L Ld d lam Λ μ K₂ e W a a' dd d' C₃ : ℝ} (hL : 2 ≤ L)
    (hlam : L ≤ lam) (hLd : 0 < Ld) (hd : 0 ≤ d) (hK₂ : 0 ≤ K₂) (he : 0 ≤ e) (hΛ : 0 ≤ Λ)
    (hμ : 0 ≤ μ) (hW : 0 ≤ W) (hC₃ : C₃ = 16 * d * K₂ * Ld / L ^ 2) (hiv : C₃ * (Λ * e) ≤ 1)
    (ha' : a' ≤ μ * W) (hd' : d' ≤ C₃ * (Λ * e) * (μ * W)) (ha : a ≤ Ld⁻¹ * lam * a')
    (hdd : dd ≤ 2 * d * (K₂ * (2 * Λ * e)) * (a' + d') + Ld⁻¹ * lam * d') :
    a ≤ Ld⁻¹ * lam * μ * W ∧ dd ≤ C₃ * (lam * Λ * e) * (Ld⁻¹ * lam * μ * W) := by
  have hlam0 : 0 ≤ lam := by linarith
  have hL0 : 0 < L := by linarith
  have hLd' : Ld ≠ 0 := hLd.ne'
  have hL0' : L ≠ 0 := hL0.ne'
  have hρ : 0 ≤ Ld⁻¹ * lam := mul_nonneg (inv_nonneg.2 hLd.le) hlam0
  have hX0 : 0 ≤ Λ * e * (μ * W) := mul_nonneg (mul_nonneg hΛ he) (mul_nonneg hμ hW)
  have hκ : 0 ≤ 2 * d * (K₂ * (2 * Λ * e)) :=
    mul_nonneg (mul_nonneg (by norm_num) hd)
      (mul_nonneg hK₂ (mul_nonneg (mul_nonneg (by norm_num) hΛ) he))
  have hvi : C₃ * (Ld⁻¹ * lam) * L ^ 2 = 16 * d * K₂ * lam := by
    rw [hC₃]
    field_simp
  have hq : L ^ 2 ≤ 2 * lam * (lam - 1) := by nlinarith
  have hdK : 0 ≤ 8 * d * K₂ := mul_nonneg (mul_nonneg (by norm_num) hd) hK₂
  have hm := mul_le_mul_of_nonneg_left hq hdK
  have hL2 : 0 < L ^ 2 := by positivity
  have hkey : 8 * d * K₂ ≤ C₃ * (Ld⁻¹ * lam) * (lam - 1) := by
    refine le_of_mul_le_mul_right ?_ hL2
    calc 8 * d * K₂ * L ^ 2 ≤ 8 * d * K₂ * (2 * lam * (lam - 1)) := hm
      _ = C₃ * (Ld⁻¹ * lam) * L ^ 2 * (lam - 1) := by rw [hvi]; ring
      _ = C₃ * (Ld⁻¹ * lam) * (lam - 1) * L ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · calc a ≤ Ld⁻¹ * lam * a' := ha
      _ ≤ Ld⁻¹ * lam * (μ * W) := mul_le_mul_of_nonneg_left ha' hρ
      _ = Ld⁻¹ * lam * μ * W := by ring
  · have i1 := mul_le_mul_of_nonneg_left ha' hκ
    have i2 := mul_le_mul_of_nonneg_left hd' hκ
    have i3 := mul_le_mul_of_nonneg_left hd' hρ
    have i4 := mul_le_mul_of_nonneg_right hiv
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd) hK₂) hX0)
    have i5 := mul_le_mul_of_nonneg_right hkey hX0
    linarith [hdd, i1, i2, i3, i4, i5]

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The composite T2-5′ at link-small level backgrounds, in column form** (CMP 98 (149),
(153)–(156), Proposition 5, at the level backgrounds; CMP 102b (72); AT LINK-SMALL BACKGROUNDS
ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the
plaquette bound (109); the regular-background form is owed). WEAKER THAN THE PRINT: as
`norm_towerNewCoordC_le`; the print's kernel domination `C₃ |A| Q_j″ |δA|` of (149) is the column
form `∑_c` (the sum over the coarse links of the norms) with the factor `C₃ Λ_m e`, `Λ_m` the
product of the level factors (the print's `C₃ |A|`, `|A| < α₁` at scale `η`); the (148) constant
`C₁″ |A|` is `(8 B / r²) s`; `C₃ = 16 d (8 B / r²) L^d / L²` (the print takes `C₃ = 6 C₁″`) ;
the `α₁`-part of the condition (155) is the premise `C₃ Λ_{j+1} e ≤ 1` (with `h1`, `h2`); its
`α₀`-part is not a premise: the level factors stay in `Λ_m` and `μ_m`. NOT STATED: the entry forms
(156), (157); at a direction carried by one link they follow from the two column bounds with the
constants `P_0` and `C₃ P_0²` (by hand, not compiled); the kernel domination (149) needs in addition
the support of the composite. Under the premises of
`differentiableAt_towerNewCoordC` with `0 < e`, for every fine field `δ` and every level
`m ∈ [j, K]`, with `μ_m = ∏_{m ≤ l < K} L^{-d} λ_l`:
`∑_c ‖z_m′(0) δ c‖ ≤ μ_m ∑_l ‖δ l‖` and
`∑_c ‖(z_m′(Z) − z_m′(0)) δ c‖ ≤ C₃ (Λ_m e) (μ_m ∑_l ‖δ l‖)` (by the chain rule at `Z` and at `0`
along the bridge and `IsStepChartAt.sum_norm_fderiv_stepChartAt_comp_sub_comp_apply_le` per level;
the ε-form of the flat `IsStepChart.sum_norm_fderiv_towerStepChart_le`). -/
theorem sum_norm_fderiv_towerNewCoordC_le
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he0 : 0 < e)
    (he : e ≤ ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4) {C₃ : ℝ}
    (hC₃ : C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2)
    (h3 : C₃ * ((∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) ≤ 1)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} (hZ : ‖Z‖ < e)
    (δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) :
    ∑ c, ‖fderiv ℂ (towerNewCoordC F U m) 0 δ c‖ ≤
        (∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))) * ∑ l, ‖δ l‖ ∧
      ∑ c, ‖(fderiv ℂ (towerNewCoordC F U m) Z - fderiv ℂ (towerNewCoordC F U m) 0) δ c‖ ≤
        C₃ * ((∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) *
          ((∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))) * ∑ l, ‖δ l‖) := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ,
      lam = fun l ↦ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := ⟨_, rfl⟩
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le N hN)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos hL0 _
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hW : 0 ≤ ∑ l, ‖δ l‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) hK₂) hLd.le)
      (by positivity)
  have hlamL : ∀ l, j ≤ l → l < K → (L : ℝ) ≤ lam l := fun l hjl hlK ↦ by
    simp only [hlam]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg hC (hY (l + 1) (by omega) (by omega)).2.2.2.1))
  have hlam1 : ∀ l, j ≤ l → l < K → 1 ≤ lam l := fun l hjl hlK ↦ by
    linarith [hlamL l hjl hlK]
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, lam l) * e ≤ r / 4 := by
    simp only [hlam]
    exact h2
  have h3' : C₃ * ((∏ l ∈ Ico (j + 1) K, lam l) * e) ≤ 1 := by
    simp only [hlam]
    exact h3
  have h00 : ‖(0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)‖ < e := by
    rw [norm_zero]
    exact he0
  have hz0 : ∀ i, j ≤ i → i ≤ K → towerNewCoordC F U i 0 = 0 := fun i hji hiK ↦ by
    have h := (hS.norm_towerNewCoordC_le hC hL hN U h0 Y α hY hρ₁ (e := 0) norm_zero.le
      (h00.trans_le he) (by rw [mul_zero]; positivity) (by rw [mul_zero]; linarith) hji hiK).2.2.2
    rw [mul_zero] at h
    exact norm_le_zero_iff.1 h
  have key : ∀ m, j ≤ m → m ≤ K →
      ∑ c, ‖fderiv ℂ (towerNewCoordC F U m) 0 δ c‖ ≤
          (∏ l ∈ Ico m K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l) * ∑ l, ‖δ l‖ ∧
        ∑ c, ‖(fderiv ℂ (towerNewCoordC F U m) Z - fderiv ℂ (towerNewCoordC F U m) 0) δ c‖ ≤
          C₃ * ((∏ l ∈ Ico m K, lam l) * e) *
            ((∏ l ∈ Ico m K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l) * ∑ l, ‖δ l‖) := by
    intro m hjm hmK
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [fderiv_towerNewCoordC_self F U hρ₁ (h00.trans_le he)]
        simp only [Ico_self, prod_empty, one_mul, ContinuousLinearMap.id_apply]
        exact le_rfl
      · rw [fderiv_towerNewCoordC_self F U hρ₁ (hZ.trans_le he),
          fderiv_towerNewCoordC_self F U hρ₁ (h00.trans_le he), sub_self]
        simp only [_root_.zero_apply, Pi.zero_apply, norm_zero, sum_const_zero, Ico_self,
          prod_empty, one_mul]
        exact mul_nonneg (mul_nonneg hC₃0 he0.le) hW
    | of_succ m hmK ih =>
      intro hjm
      obtain ⟨ihl, ihg⟩ := ih (by omega)
      obtain ⟨-, hYh, hYr, hα, hp⟩ := hY (m + 1) (by omega) hmK
      have hM : M₀ ≤ towerSize L N m := hN.trans (by
        rw [towerSize_eq]
        exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
      have hΛ0 : 0 ≤ ∏ l ∈ Ico (m + 1) K, lam l := prod_nonneg fun l hl ↦ by
        obtain ⟨hl1, hl2⟩ := mem_Ico.1 hl
        linarith [hlam1 l (by omega) hl2]
      have hμ0 : 0 ≤ ∏ l ∈ Ico (m + 1) K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l :=
        prod_nonneg fun l hl ↦ by
          obtain ⟨hl1, hl2⟩ := mem_Ico.1 hl
          exact mul_nonneg (inv_nonneg.2 hLd.le) (by linarith [hlam1 l (by omega) hl2])
      have hgr := (hS.norm_towerNewCoordC_le hC hL hN U h0 Y α hY hρ₁ hZ.le (hZ.trans_le he) h1
        h2 (m := m + 1) (by omega) hmK).2.2.2
      have hy' : ‖towerNewCoordC F U (m + 1) Z‖ ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e := by
        simp only [hlam]
        exact hgr
      have h5 := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j + 1) (b := m + 1) (by omega)
        (by omega)
      have hs0 : 0 ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e :=
        mul_nonneg (mul_nonneg (by norm_num) hΛ0) he0.le
      have hs : 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e ≤ r / 4 := by
        have h6 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0.le
        linarith
      have hiv : C₃ * ((∏ l ∈ Ico (m + 1) K, lam l) * e) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 he0.le) hC₃0).trans h3'
      have hchZ := (hS.differentiableAt_towerNewCoordC hC hL hN U h0 Y α hY hρ₁ he h1 h2 hZ hjm
        hmK.le).2 hmK
      have hch0' := (hS.differentiableAt_towerNewCoordC hC hL hN U h0 Y α hY hρ₁ he h1 h2 h00 hjm
        hmK.le).2 hmK
      have hch0 : fderiv ℂ (towerNewCoordC F U m) 0 =
          (fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1))) 0).comp
            (fderiv ℂ (towerNewCoordC F U (m + 1)) 0) :=
        hch0'.trans (congrArg (fun z ↦
          (fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1))) z).comp
            (fderiv ℂ (towerNewCoordC F U (m + 1)) 0)) (hz0 (m + 1) (by omega) hmK))
      have hcol := hS.sum_norm_fderiv_stepChartAt_comp_sub_comp_apply_le hC hM hYh hYr hα hp hs0
        hs hy' (fderiv ℂ (towerNewCoordC F U (m + 1)) Z) (fderiv ℂ (towerNewCoordC F U (m + 1)) 0)
        δ
      have hlin := sum_norm_le_of_lineSumKernelBound (mul_nonneg hC hα) (fun c ↦
        hS.norm_fderiv_le (towerSize L N m) hM (Y (m + 1)) hYh hYr c (α (m + 1)) hα
          (fun p _ ↦ hp p) (fderiv ℂ (towerNewCoordC F U (m + 1)) 0 δ))
      have hlm : (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (m + 1)) = lam m := by
        simp only [hlam]
      rw [hlm] at hcol hlin
      have hcol' : ∑ c, ‖(((fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m)
            (Y (m + 1))) (towerNewCoordC F U (m + 1) Z)).comp
            (fderiv ℂ (towerNewCoordC F U (m + 1)) Z) -
          (fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1))) 0).comp
            (fderiv ℂ (towerNewCoordC F U (m + 1)) 0)) δ) c‖ ≤
          2 * Fintype.card ι * (8 * B / r ^ 2 * (2 * (∏ l ∈ Ico (m + 1) K, lam l) * e)) *
            (∑ c, ‖fderiv ℂ (towerNewCoordC F U (m + 1)) 0 δ c‖ +
              ∑ c, ‖(fderiv ℂ (towerNewCoordC F U (m + 1)) Z -
                fderiv ℂ (towerNewCoordC F U (m + 1)) 0) δ c‖) +
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam m *
            ∑ c, ‖(fderiv ℂ (towerNewCoordC F U (m + 1)) Z -
              fderiv ℂ (towerNewCoordC F U (m + 1)) 0) δ c‖ := hcol
      have hlin' : ∑ c, ‖((fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m)
            (Y (m + 1))) 0).comp (fderiv ℂ (towerNewCoordC F U (m + 1)) 0)) δ c‖ ≤
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam m *
            ∑ c, ‖fderiv ℂ (towerNewCoordC F U (m + 1)) 0 δ c‖ := hlin
      have hΛs : ∏ l ∈ Ico m K, lam l = lam m * ∏ l ∈ Ico (m + 1) K, lam l :=
        prod_eq_prod_Ico_succ_bot hmK lam
      have hμs : ∏ l ∈ Ico m K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l =
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam m *
            ∏ l ∈ Ico (m + 1) K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l :=
        prod_eq_prod_Ico_succ_bot hmK (fun l ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l)
      rw [hΛs, hμs, hchZ, hch0]
      exact column_le_of_step hL2 (hlamL m hjm hmK) hLd hd0 hK₂ he0.le hΛ0 hμ0 hW hC₃ hiv ihl
        ihg hlin' hcol'
  have hk := key m hjm hmK
  subst hlam
  exact hk

end IsStepChartAt

variable (A) in
/-- **The composite T2-5′ in column form for the step of (0.4), constants before the threshold and
the torus** (CMP 98 (149), (153)–(156), on the print's contours `contourFamily`, CMP 109 (0.4); AT
LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds
are all `V₀` with the plaquette bound (109); the regular-background form is owed). WEAKER THAN THE
PRINT: as `IsStepChartAt.sum_norm_fderiv_towerNewCoordC_le` and `exists_norm_towerNewCoordC_le`.
BINDERS: `r, B, r₀, C₁′, ρ₁` are chosen first (so `C₃ = 16 d (8 B / r²) L^d / L²` is fixed by them
and `L`), then the threshold `M₀`, the torus `N` and the depth `K`, the background `U`, the loop
ball `ρ`, the level `j`, the level backgrounds `Y`, `α`, the radius `e`, the field `Z` and the
direction `δ`: the constants do not depend on `M₀`, `N`, `K`, `U`, `Z` or `δ`. Under the premises
of `exists_norm_towerNewCoordC_sub_fderiv_le` with `0 < e ≤ ρ₁`, `‖Z‖ < e` and
`C₃ Λ_{j+1} e ≤ 1`, the two column bounds of `IsStepChartAt.sum_norm_fderiv_towerNewCoordC_le`
hold at every level `m ∈ [j, K]`. -/
theorem exists_sum_norm_fderiv_towerNewCoordC_le [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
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
      ∀ e : ℝ, 0 < e → e ≤ ρ₁ →
      8 * (8 * B / r ^ 2) *
        (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
        r / 4 →
      16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
        ((∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) ≤ 1 →
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ‖Z‖ < e →
      ∀ δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ∀ m, j ≤ m → m ≤ K →
        ∑ c, ‖fderiv ℂ (towerNewCoordC contourFamily U m) 0 δ c‖ ≤
            (∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
              ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))) * ∑ l, ‖δ l‖ ∧
          ∑ c, ‖(fderiv ℂ (towerNewCoordC contourFamily U m) Z -
              fderiv ℂ (towerNewCoordC contourFamily U m) 0) δ c‖ ≤
            16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
              ((∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) *
              ((∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
                ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))) * ∑ l, ‖δ l‖) := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', H⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  refine ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', ρ₁, hρ₁, fun M₀ hM₀ hM₀4 N K _ hN U ρ hρ harg j
    hloops Y α hY e he0 he h1 h2 h3 Z hZ δ m hjm hmK ↦ ?_⟩
  have h0 := towerNewAverageUnits_toUnits_of_loops contourFamily U hρ harg hloops
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  exact (H M₀ hM₀ hM₀4).sum_norm_fderiv_towerNewCoordC_le hC₁' hL hN U h0 Y α hY hlog' he0 he h1
    h2 rfl h3 hZ δ hjm hmK

end LatticeGauge
