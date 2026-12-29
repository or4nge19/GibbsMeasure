/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteFine
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeColumn

/-!
# The column induction (149)–(155) and the entries (156), (157) at root-average level backgrounds

Of CMP 98 Proposition 5 (PDF p. 42) this is the right-hand members of (156) and (157), `< 1 +
2C₁′α₀ + C₃α₁` and `< C₃α₁`, in the form: for `‖Z‖ < e` and a direction carried by one fine link,
every entry at a coarse link is bounded with the constants `Γ`, `C₃` of this statement (at `m = 0`,
after the factor `η^{1-d}` of (138): `Γ (1 + C₃ Γ e/η)` for `1 + 2C₁′α₀ + C₃α₁` and `C₃ Γ² e/η` for
`C₃α₁`, `e = ηα₁`). Not stated: the middle members with `|A|`; the constants `1 + 2C₁′α₀` and `C₃ =
6C₁″`; the pointwise dominations (143), (146)–(147), (149), (154) by `Q_j|δA|`, `Q_j″|δA|` (PDF pp.
39–41) — the bound is the same for every pair of links and says nothing of the support; the
differentiability of the chart at `Z` (the statement bounds `fderiv`, which is `0` where the chart
is not differentiable; under the premises of the bundle it is
`differentiableAt_towerNewCoordC_of_plaquette`). `Γ` is taken at the threshold `α₀` of the bundle,
not at the (52) constant. In (144) and (154) the print applies its `C₁′` at `Ū₀ʲ` without the factor
`L²` that (139) (PDF p. 39) carries with the plain bound (109) (PDF p. 34): no statement here is
"with `1 + 2C₁′α₀`".

ON THE PRINT'S ROUTE, AT THE ROOT-AVERAGE LEVEL BACKGROUNDS WITH THE PLAQUETTE BOUND (109):
T. Bałaban, CMP 98 (1985) 17, the proof of Proposition 5, (143), (149)–(155) (PDF pp. 39–41), and
its statement (156)–(157) (PDF p. 42), along the levels of the continued chart `towerNewCoordC`,
with the bridge (150) at the root averages `levelFieldN U (m + 1)` themselves and one step with
`IsStepChartAtPlaquette` per level; no gauge, no logarithm of the backgrounds, no smallness of
their links. IN COLUMN FORM, said first: the print's (143), (149) and (154) are pointwise
dominations by `Q_j |δA|` and `C₃ |A| Q″_j |δA|`; here the induction runs in the column norm
`∑_c ‖·‖` ((139)–(140) summed, `sum_norm_le_of_lineSumKernelBound`), and (156), (157) are stated
at a direction carried by one link `b` (an entry is at most its column sum), in the norm of the
algebra, the field in the sup norm. THE LETTER `C₁′`: one letter throughout, the bundle's `C₁′`,
which stands for the `C₁′` of (139) (PDF p. 39) times `L³` (the `L` of (122) and the `L²` of
(139)); every constant here is derived from it (the product of the level factors, `C₃`), none is
stated "with `1 + 2 C₁′ α₀`" of (146), (147), (156).

* `IsStepChartAtPlaquette.sum_norm_fderiv_pairChart_zero_apply_le` — one level of (143) in column
  form at a (109) background ((139)–(140) summed).
* `IsStepChartAtPlaquette.towerNewCoordC_eventuallyEq_pairChart_of_plaquette`,
  `IsStepChartAtPlaquette.differentiableAt_towerNewCoordC_of_plaquette` — the bridge near the
  field and the chain rule of (150), (153).
* `IsStepChartAtPlaquette.sum_norm_fderiv_towerNewCoordC_le_of_plaquette` — (143) and (149) in
  column form along the levels, by the induction (153)–(155).
* `IsStepChartAtPlaquette.norm_fderiv_towerNewCoordC_single_le_of_plaquette` — (156), (157) in
  entry form.
* AT THE INSTANCE (the step of (0.4) with `contourFamily`, the four constants of
  `isStepChartAtPlaquette_stepNewAverageUnits` before the threshold, the torus, the depth and the
  background): `exists_norm_fderiv_pairChart_sub_fderiv_zero_apply_le_contourFamily` ((148)),
  `exists_norm_pairChart_sub_fderiv_le_contourFamily` (one level of (128), (132)),
  `exists_sum_norm_fderiv_pairChart_comp_sub_comp_apply_le_contourFamily` (one level of the chain
  rule (153) with (148) and (139) inserted), and
  `exists_norm_fderiv_towerNewCoordC_single_le_of_fine_plaquette` ((156), (157) from the plaquette
  bound (52) alone, uniform in the depth).
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsStepChartAtPlaquette

variable {L M₀ : ℕ} [NeZero L] {r B α₀ C₁' : ℝ}

/-- **One level of (143) in column form at a background with the plaquette bound (109)** (CMP 98
(139)–(140), PDF p. 39, summed over the coarse links). WEAKER THAN THE PRINT, said first: the
column norm `∑_c ‖·‖` in the place of the pointwise `|Q_{V₀} A| ≤ Q|A|`,
`|Q″(V₀) A| ≤ C₁′ L² α₀ Q″|A|`; the bundle's `C₁′` stands for `C₁′ L³` with the `C₁′` of (139);
the plaquette premise on the whole level torus. For a step with the bundle, `0 ≤ C₁′`, a torus
`M ≥ M₀` and a unitary `V₀` whose plaquettes are within `0 ≤ α ≤ α₀` of `1`, the linear part of
the chart (121) at `V₀` has `∑_c ‖Q′(V₀; 0) w c‖ ≤ L^{-d} (L + 2 d C₁′ α) ∑_l ‖w l‖`. -/
theorem sum_norm_fderiv_pairChart_zero_apply_le
    {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
    (hS : IsStepChartAtPlaquette L M₀ S r B α₀ C₁') (hC : 0 ≤ C₁') {M : ℕ} [NeZero M]
    (hM : M₀ ≤ M) (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hαα₀ : α ≤ α₀)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α)
    (w : LatticeLink (ι → ZMod (L * M)) ι → A) :
    ∑ c, ‖fderiv ℂ (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A)
        (c' : LatticeLink (ι → ZMod M) ι) ↦
      -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c' *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c')⁻¹ : Aˣ) : A))) 0 w c‖ ≤
      ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L + 2 * Fintype.card ι * (C₁' * α)) * ∑ l, ‖w l‖ :=
  sum_norm_le_of_lineSumKernelBound (mul_nonneg hC hα) fun c ↦
    (congrArg (fun x : A ↦ ‖x‖)
      (hS.fderiv_pairChart_apply hM V₀ hαα₀ hp (mem_ball_self hS.flat.pos) w c)).trans_le
      (hS.norm_fderiv_le M hM V₀ c α hα hαα₀ (fun p _ ↦ hp p) w)

variable {F : (ι → ℤ) → Finset (List (ι × Bool))}

/-- **The bridge (150) on a neighbourhood of the field, at root-average level backgrounds with the
plaquette bound (109)** (CMP 98 (150), PDF p. 40, the form differentiated in (153), PDF p. 41).
A THEOREM WITH PREMISES, named first: `hS` (the one-step bundle at parameters `r, B, α₀, C₁′`),
`h0` (the new averages of `U` at the background `U` are its root averages on the levels
`m ≥ j`; supplied from (52) in `towerNewAverageUnits_toUnits_of_fine_plaquette`), `hα` (the
plaquettes of the root average of each level `m ∈ (j, K]` within `α_m ≤ α₀`), the smallness
`h1`, `h2`, and `‖Z‖ < e ≤ ρ₁` (the open ball). In the print (150) holds by the definition of
`Q_j`. Conclusion: at every level `j ≤ m < K` the continued chart of level `m` agrees NEAR `Z`
with one step at `levelFieldN U (m + 1)` (no logarithm of it) read at the continued chart of
level `m + 1` (`norm_towerNewCoordC_le_of_plaquette` at every field of the open ball). -/
theorem towerNewCoordC_eventuallyEq_pairChart_of_plaquette
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (α : ℕ → ℝ)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he : e ≤ ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} (hZ : ‖Z‖ < e) {m : ℕ} (hjm : j ≤ m)
    (hmK : m < K) :
    towerNewCoordC F U m =ᶠ[𝓝 Z] fun Z' c ↦
      -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
          (expField (towerNewCoordC F U (m + 1) Z') *
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
        (stepNewAverageUnits F L (towerSize L N m)
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A)) :=
  eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hZ)) fun _ hZ' ↦
    (hS.norm_towerNewCoordC_le_of_plaquette hC hL hN U h0 α hα hρ₁ (mem_ball_zero_iff.1 hZ').le
      ((mem_ball_zero_iff.1 hZ').trans_le he) h1 h2 hjm hmK.le).1 hmK

/-- **Every level of the continued chart is differentiable at the field, by the chain rule along
the bridge, at root-average level backgrounds with the plaquette bound (109)** (CMP 98 (150)
differentiated, PDF pp. 40–41; (153) is the same identity for the remainders `C_j`). A THEOREM
WITH THE PREMISES of `towerNewCoordC_eventuallyEq_pairChart_of_plaquette`, named there first.
Conclusion: at every level `m ∈ [j, K]` the continued chart is differentiable at `Z`, and for
`m < K` its derivative is `T_m′(z_{m+1}(Z)) ∘ z_{m+1}′(Z)`, `T_m` the chart (121) of one step at
the root average `levelFieldN U (m + 1)`. -/
theorem differentiableAt_towerNewCoordC_of_plaquette
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (α : ℕ → ℝ)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he : e ≤ ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} (hZ : ‖Z‖ < e) {m : ℕ} (hjm : j ≤ m)
    (hmK : m ≤ K) :
    DifferentiableAt ℂ (towerNewCoordC F U m) Z ∧
      (m < K → fderiv ℂ (towerNewCoordC F U m) Z =
        (fderiv ℂ (fun (z : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A)
            (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) ↦
          -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
              (expField z * (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
            (stepNewAverageUnits F L (towerSize L N m)
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A)))
          (towerNewCoordC F U (m + 1) Z)).comp (fderiv ℂ (towerNewCoordC F U (m + 1)) Z)) := by
  have hr := hS.flat.pos
  have hZρ : ‖Z‖ < ρ₁ := hZ.trans_le he
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlam1 : ∀ l, j ≤ l → l < K →
      1 ≤ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := fun l hjl hlK ↦
    le_add_of_le_of_nonneg hL1 (mul_nonneg (by positivity)
      (mul_nonneg hC (hα (l + 1) (by omega) (by omega)).1))
  have he0 : 0 ≤ e := (norm_nonneg _).trans hZ.le
  revert hjm
  induction hmK using Nat.decreasingInduction with
  | self =>
    intro _
    exact ⟨differentiableAt_id.congr_of_eventuallyEq
      (towerNewCoordC_eventuallyEq_self F U hρ₁ hZρ), fun h ↦ absurd h (lt_irrefl K)⟩
  | of_succ m hmK ih =>
    intro hjm
    have hd := (ih (by omega)).1
    obtain ⟨-, hαα, hp⟩ := hα (m + 1) (by omega) hmK
    have hM : M₀ ≤ towerSize L N m := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
    have hgr := (hS.norm_towerNewCoordC_le_of_plaquette hC hL hN U h0 α hα hρ₁ hZ.le hZρ h1 h2
      (m := m + 1) (by omega) hmK).2.2.2
    have h5 : ∏ l ∈ Ico (m + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
        ∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) :=
      prod_Ico_le_prod_Ico_of_one_le hlam1 (by omega) (by omega)
    have h6 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0
    have hz : towerNewCoordC F U (m + 1) Z ∈ ball 0 r := mem_ball_zero_iff.2 (by linarith)
    have hT := (hS.analyticOnNhd_pairChart hM (levelFieldN A L N K U (m + 1)) hαα hp
      (towerNewCoordC F U (m + 1) Z) hz).differentiableAt
    have hev := hS.towerNewCoordC_eventuallyEq_pairChart_of_plaquette hC hL hN U h0 α hα hρ₁ he
      h1 h2 hZ hjm hmK
    exact ⟨(hT.comp Z hd).congr_of_eventuallyEq hev,
      fun _ ↦ hev.fderiv_eq.trans (fderiv_fun_comp Z hT hd)⟩

/-- Of CMP 98 Proposition 5 (PDF p. 42) this is the right-hand members of (156) and (157), `< 1 +
2C₁′α₀ + C₃α₁` and `< C₃α₁`, in column form: a bound on `Σ_c`. Not stated: the middle members with
`|A|`; the constants `1 + 2C₁′α₀` and `C₃ = 6C₁″`; the pointwise dominations (143), (146)–(147),
(149), (154) by `Q_j|δA|`, `Q_j″|δA|` (PDF pp. 39–41) — the bound is the same for every pair of
links and says nothing of the support; the differentiability of the chart at `Z` (the statement
bounds `fderiv`, which is `0` where the chart is not differentiable; under the premises of the
bundle it is `differentiableAt_towerNewCoordC_of_plaquette`).

**CMP 98 (143) and (149) in column form along the levels, at root-average level backgrounds
with the plaquette bound (109), by the induction (153)–(155)** (Proposition 5's proof, PDF
pp. 39–41). A THEOREM WITH PREMISES, named first: those of
`towerNewCoordC_eventuallyEq_pairChart_of_plaquette` (`hS` at parameter constants, `h0`, `hα`,
`h1`, `h2`), `0 < e`, `C₃ = 16 d (8 B / r²) L^d / L²` (the print takes `C₃ = 6 C₁″`) and the
`α₁`-part of (155), `C₃ Λ_{j+1} e ≤ 1`; the `α₀`-part of (155) is not a premise: the level
factors `λ_l = L + 2 d C₁′ α_{l+1}` stay in `Λ_m = ∏_{m ≤ l < K} λ_l` and
`μ_m = ∏_{m ≤ l < K} L^{-d} λ_l`. COLUMN FORM, said first: the print's (143) is
`|Q_j(U₀) A| ≤ Q_j|A| + 2 C₁′ α₀ (Lʲη)² Q_j″|A|` and (149) is `C₃ |A| Q″_j |δA|`, pointwise; here
`∑_c ‖z_m′(0) δ c‖ ≤ μ_m ∑_l ‖δ l‖` and
`∑_c ‖(z_m′(Z) − z_m′(0)) δ c‖ ≤ C₃ (Λ_m e) (μ_m ∑_l ‖δ l‖)` at every level `m ∈ [j, K]` (the
print's `C₃ |A|` with `|A| < α₁` at the scale `η`), with the bundle's `C₁′` (the `C₁′` of (139)
times `L³`). Proof: the chain rule at `Z` and at `0` along the bridge (`z_{m+1}(0) = 0` from the
growth at `e = 0`), one level by `sum_norm_fderiv_pairChart_comp_sub_comp_apply_le` (the chain
rule (153) with (148) and (139) inserted) and `sum_norm_fderiv_pairChart_zero_apply_le`, the
growth (131) for the size of `z_{m+1}(Z)`, and the arithmetic `column_le_of_step`. -/
theorem sum_norm_fderiv_towerNewCoordC_le_of_plaquette
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (α : ℕ → ℝ)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m)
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
      (mul_nonneg hC (hα (l + 1) (by omega) (by omega)).1))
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
    have h := (hS.norm_towerNewCoordC_le_of_plaquette hC hL hN U h0 α hα hρ₁ (e := 0)
      norm_zero.le (h00.trans_le he) (by rw [mul_zero]; positivity) (by rw [mul_zero]; linarith)
      hji hiK).2.2.2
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
      obtain ⟨hαn, hαα, hp⟩ := hα (m + 1) (by omega) hmK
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
      have hgr := (hS.norm_towerNewCoordC_le_of_plaquette hC hL hN U h0 α hα hρ₁ hZ.le
        (hZ.trans_le he) h1 h2 (m := m + 1) (by omega) hmK).2.2.2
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
      have hchZ := (hS.differentiableAt_towerNewCoordC_of_plaquette hC hL hN U h0 α hα hρ₁ he h1
        h2 hZ hjm hmK.le).2 hmK
      have hch0' := (hS.differentiableAt_towerNewCoordC_of_plaquette hC hL hN U h0 α hα hρ₁ he
        h1 h2 h00 hjm hmK.le).2 hmK
      have hch0 : fderiv ℂ (towerNewCoordC F U m) 0 =
          (fderiv ℂ (fun (z : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A)
              (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) ↦
            -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (expField z * (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
              (stepNewAverageUnits F L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) 0).comp
            (fderiv ℂ (towerNewCoordC F U (m + 1)) 0) :=
        hch0'.trans (congrArg (fun z ↦
          (fderiv ℂ (fun (z : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A)
              (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) ↦
            -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (expField z * (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
              (stepNewAverageUnits F L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) z).comp
            (fderiv ℂ (towerNewCoordC F U (m + 1)) 0)) (hz0 (m + 1) (by omega) hmK))
      have hcol := hS.sum_norm_fderiv_pairChart_comp_sub_comp_apply_le hC hM
        (levelFieldN A L N K U (m + 1)) hαn hαα hp hs0 hs hy'
        (fderiv ℂ (towerNewCoordC F U (m + 1)) Z) (fderiv ℂ (towerNewCoordC F U (m + 1)) 0) δ
      have hlin := hS.sum_norm_fderiv_pairChart_zero_apply_le hC hM
        (levelFieldN A L N K U (m + 1)) hαn hαα hp (fderiv ℂ (towerNewCoordC F U (m + 1)) 0 δ)
      have hlm : (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (m + 1)) = lam m := by
        simp only [hlam]
      rw [hlm] at hcol hlin
      have hΛs : ∏ l ∈ Ico m K, lam l = lam m * ∏ l ∈ Ico (m + 1) K, lam l :=
        prod_eq_prod_Ico_succ_bot hmK lam
      have hμs : ∏ l ∈ Ico m K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l =
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam m *
            ∏ l ∈ Ico (m + 1) K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l :=
        prod_eq_prod_Ico_succ_bot hmK (fun l ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l)
      rw [hΛs, hμs, hchZ, hch0]
      exact column_le_of_step hL2 (hlamL m hjm hmK) hLd hd0 hK₂ he0.le hΛ0 hμ0 hW hC₃ hiv ihl
        ihg hlin hcol
  have hk := key m hjm hmK
  subst hlam
  exact hk

/-- Of CMP 98 Proposition 5 (PDF p. 42) this is the right-hand members of (156) and (157), `< 1 +
2C₁′α₀ + C₃α₁` and `< C₃α₁`, in the form: for `‖Z‖ < e` and a direction carried by one fine link,
every entry at a coarse link is bounded with the constants `Γ`, `C₃` of this statement (at `m = 0`,
after the factor `η^{1-d}` of (138): `Γ (1 + C₃ Γ e/η)` for `1 + 2C₁′α₀ + C₃α₁` and `C₃ Γ² e/η` for
`C₃α₁`, `e = ηα₁`). Not stated: the middle members with `|A|`; the constants `1 + 2C₁′α₀` and `C₃ =
6C₁″`; the pointwise dominations (143), (146)–(147), (149), (154) by `Q_j|δA|`, `Q_j″|δA|` (PDF pp.
39–41) — the bound is the same for every pair of links and says nothing of the support; the
differentiability of the chart at `Z` (the statement bounds `fderiv`, which is `0` where the chart
is not differentiable; under the premises of the bundle it is
`differentiableAt_towerNewCoordC_of_plaquette`). `Γ` is taken at the threshold `α₀` of the bundle,
not at the (52) constant. In (144) and (154) the print applies its `C₁′` at `Ū₀ʲ` without the factor
`L²` that (139) (PDF p. 39) carries with the plain bound (109) (PDF p. 34): no statement here is
"with `1 + 2C₁′α₀`".

**CMP 98 (156), (157) in entry form at root-average level backgrounds with the plaquette bound
(109)** (Proposition 5, PDF p. 42). A THEOREM WITH THE PREMISES of
`sum_norm_fderiv_towerNewCoordC_le_of_plaquette`, named there first. ENTRY FORM FROM THE COLUMN
FORM, said first: at a direction carried by one fine link `b`, `δ = Pi.single b w`, every entry at
a coarse link `c` is at most its column sum; in the norm of the algebra, the field in the sup
norm; the print's `|A|` is the radius `e > ‖Z‖`; the bundle's `C₁′` (the `C₁′` of (139) times
`L³`), the constants `μ_m`, `Λ_m`, `C₃` derived, none "with `1 + 2 C₁′ α₀`". At level `m` the
derivative of the continued chart (the print's `Q_{K-m}(U₀, ·)`, `Z = ηA`) has
`‖z_m′(Z) δ c‖ ≤ μ_m (1 + C₃ Λ_m e) ‖w‖` ((156)) and
`‖(z_m′(Z) − z_m′(0)) δ c‖ ≤ C₃ (Λ_m e) (μ_m ‖w‖)` ((157), the derivative of the remainder
`C_{K-m}`); the print's functional derivative (138) is `η^{1-d}` times these entries at `m = 0`. -/
theorem norm_fderiv_towerNewCoordC_single_le_of_plaquette
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (α : ℕ → ℝ)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he0 : 0 < e)
    (he : e ≤ ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4) {C₃ : ℝ}
    (hC₃ : C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2)
    (h3 : C₃ * ((∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) ≤ 1)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} (hZ : ‖Z‖ < e)
    (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (w : A) {m : ℕ} (hjm : j ≤ m)
    (hmK : m ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    ‖fderiv ℂ (towerNewCoordC F U m) Z (Pi.single b w) c‖ ≤
        (∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))) *
          (1 + C₃ * ((∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e)) *
          ‖w‖ ∧
      ‖(fderiv ℂ (towerNewCoordC F U m) Z - fderiv ℂ (towerNewCoordC F U m) 0)
          (Pi.single b w) c‖ ≤
        C₃ * ((∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) *
          ((∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))) * ‖w‖) := by
  obtain ⟨H1, H2⟩ := hS.sum_norm_fderiv_towerNewCoordC_le_of_plaquette hC hL hN U h0 α hα hρ₁
    he0 he h1 h2 hC₃ h3 hZ (Pi.single b w) hjm hmK
  have hW : ∑ l, ‖(Pi.single b w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l‖ = ‖w‖ := by
    rw [sum_eq_single_of_mem b (mem_univ b) fun l _ hl ↦ ?_]
    · rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hl, norm_zero]
  rw [hW] at H1 H2
  have e1 : ‖fderiv ℂ (towerNewCoordC F U m) 0 (Pi.single b w) c‖ ≤
      ∑ c', ‖fderiv ℂ (towerNewCoordC F U m) 0 (Pi.single b w) c'‖ :=
    single_le_sum (f := fun c' ↦ ‖fderiv ℂ (towerNewCoordC F U m) 0 (Pi.single b w) c'‖)
      (fun _ _ ↦ norm_nonneg _) (mem_univ c)
  have e2 : ‖(fderiv ℂ (towerNewCoordC F U m) Z - fderiv ℂ (towerNewCoordC F U m) 0)
      (Pi.single b w) c‖ ≤
      ∑ c', ‖(fderiv ℂ (towerNewCoordC F U m) Z - fderiv ℂ (towerNewCoordC F U m) 0)
        (Pi.single b w) c'‖ :=
    single_le_sum (f := fun c' ↦ ‖(fderiv ℂ (towerNewCoordC F U m) Z -
      fderiv ℂ (towerNewCoordC F U m) 0) (Pi.single b w) c'‖) (fun _ _ ↦ norm_nonneg _)
      (mem_univ c)
  have e3 : fderiv ℂ (towerNewCoordC F U m) Z (Pi.single b w) c =
      fderiv ℂ (towerNewCoordC F U m) 0 (Pi.single b w) c +
        (fderiv ℂ (towerNewCoordC F U m) Z - fderiv ℂ (towerNewCoordC F U m) 0)
          (Pi.single b w) c := by
    rw [_root_.sub_apply, Pi.sub_apply]
    abel
  have e4 := norm_add_le (fderiv ℂ (towerNewCoordC F U m) 0 (Pi.single b w) c)
    ((fderiv ℂ (towerNewCoordC F U m) Z - fderiv ℂ (towerNewCoordC F U m) 0)
      (Pi.single b w) c)
  have e5 := e1.trans H1
  have e6 := e2.trans H2
  refine ⟨?_, e6⟩
  rw [e3]
  linarith [e4, e5, e6]

end IsStepChartAtPlaquette

/-! ### At the step of (0.4): constants before the threshold, torus, depth and background -/

variable (A) in
/-- **CMP 98 (148) at the carrier's step, at a background with the plaquette bound (109)** (PDF p.
40: "|⟨δC(V₀, A)/δA, δA⟩| ≤ C₁″|A|Q″|δA| following easily from general properties of the function
C(V₀, A)"; `IsStepChartAtPlaquette.norm_fderiv_pairChart_sub_fderiv_zero_apply_le` at the instance
`isStepChartAtPlaquette_stepNewAverageUnits`). WEAKER THAN THE PRINT, said first: `C₁″ |A|` is `(8 B
/ r²) s` with `s` a bound of the field on the double block; the factor `L^{-d}` of `Q″` (140) is
absorbed; (109) on the double block, `≤` (a reading of the print's `p ⊂ Ω′`, strict); the constants
depend on `d`, `L` and the algebra; the carrier's new average (CMP 109 (0.4) with the mean over its
contour family, where CMP 98 has (15) and one contour per block point). THE BINDERS: `r, B, α₀` (the
bundle's `C₁′` does not enter (148)) are chosen first, then the threshold `M₀`, the torus `M`,
the background `V₀`, the coarse link `c`, the field `z` and its bound `s`, the direction `δ`. -/
theorem exists_norm_fderiv_pairChart_sub_fderiv_zero_apply_le_contourFamily
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι),
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
          torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α₀) →
      ∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (s : ℝ), 0 ≤ s → s ≤ r / 4 →
      (∀ l ∈ LargeField.doubleBlockLinks L M c, ‖z l‖ ≤ s) →
      ∀ δ : LatticeLink (ι → ZMod (L * M)) ι → A,
      ‖fderiv ℂ (fun w : LatticeLink (ι → ZMod (L * M)) ι → A ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (expField w * (Unitary.toUnits ∘ V₀)) c *
            (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) z δ -
        fderiv ℂ (fun w : LatticeLink (ι → ZMod (L * M)) ι → A ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (expField w * (Unitary.toUnits ∘ V₀)) c *
            (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 δ‖ ≤
        8 * B / r ^ 2 * s * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖δ l‖ := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', -, H⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  exact ⟨r, hr, B, hB, α₀, hα₀, fun M₀ hM₀ hM₀4 M _ hM V₀ c hp z s hs0 hs hzs δ ↦
    (H M₀ hM₀ hM₀4).norm_fderiv_pairChart_sub_fderiv_zero_apply_le hM V₀ c hp hs0 hs hzs δ⟩

variable (A) in
/-- **One level of CMP 98 (128), (132) at the carrier's step, at a level background with the
plaquette bound (109)** (PDF pp. 37–38; `IsStepChartAtPlaquette.norm_pairChart_sub_fderiv_le` at
the instance `isStepChartAtPlaquette_stepNewAverageUnits`). WEAKER THAN THE PRINT, said first: the
print's `C₁ (L|A|)²` is `(8 B / r²) x²`; the plaquette premise on the whole level torus; the
bundle's `C₁′` stands for the `C₁′` of (139), PDF p. 39, times `L³`; constants of `d`, `L` and the
algebra; the carrier's new average. THE BINDERS: `r, B, α₀, C₁′` first, then the threshold `M₀`,
the torus `M`, the background `V₀`, its plaquette bound `α ≤ α₀`, the fields `a`, `b` and `x`.
Conclusion: `‖T a − T′(0) b‖ ≤ (L + 2 d C₁′ α) ‖a − b‖ + (8 B / r²) x²` for `‖a‖ ≤ x ≤ r / 4`, in
the sup norm, `T` the chart (121) of all coarse links at `V₀`. -/
theorem exists_norm_pairChart_sub_fderiv_le_contourFamily [FiniteDimensional ℂ A] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
      ∀ (a b : LatticeLink (ι → ZMod (L * M)) ι → A) (x : ℝ), ‖a‖ ≤ x → x ≤ r / 4 →
      ‖(fun c : LatticeLink (ι → ZMod M) ι ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (expField a * (Unitary.toUnits ∘ V₀)) c *
            (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) -
        fderiv ℂ (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A)
            (c : LatticeLink (ι → ZMod M) ι) ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (expField z * (Unitary.toUnits ∘ V₀)) c *
            (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 b‖ ≤
        (L + 2 * Fintype.card ι * (C₁' * α)) * ‖a - b‖ + 8 * B / r ^ 2 * x ^ 2 := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', H⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  exact ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', fun M₀ hM₀ hM₀4 M _ hM V₀ α hα hαα₀ hp a b x ha hx ↦
    (H M₀ hM₀ hM₀4).norm_pairChart_sub_fderiv_le hC₁' hM V₀ hα hαα₀ hp ha hx⟩

variable (A) in
/-- **One level of the chain rule (153) of CMP 98 with (148) and (139) inserted, at the carrier's
step, at a level background with the plaquette bound (109), in column sums** (PDF p. 41;
`IsStepChartAtPlaquette.sum_norm_fderiv_pairChart_comp_sub_comp_apply_le` at the instance
`isStepChartAtPlaquette_stepNewAverageUnits`). It is not (154): (154) inserts in addition (143),
the induction hypothesis (149) and the bound of `C_j` of Proposition 4, none of which is here
(they are in `IsStepChartAtPlaquette.sum_norm_fderiv_towerNewCoordC_le_of_plaquette`). WEAKER
THAN THE PRINT, said first: column sums over the coarse links in the place of the pointwise
`Q″_{j+1}|δA|`; `C₁″ |A|` is `(8 B / r²) s`; the bundle's `C₁′` is the `C₁′` of (139) times `L³`;
the plaquette premise on the whole level torus; constants of `d`, `L` and the algebra; the
carrier's new average. THE BINDERS: `r, B, α₀, C₁′` first, then the threshold `M₀`, the torus `M`,
the background `V₀`, `α ≤ α₀`, the field `z` with `‖z‖ ≤ s ≤ r / 4`, the space `V`, the two
linear maps and the direction. -/
theorem exists_sum_norm_fderiv_pairChart_comp_sub_comp_apply_le_contourFamily
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
      ∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (s : ℝ), 0 ≤ s → s ≤ r / 4 → ‖z‖ ≤ s →
      ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
        (Dz D0 : V →L[ℂ] (LatticeLink (ι → ZMod (L * M)) ι → A)) (δ : V),
      ∑ c, ‖(((fderiv ℂ (fun (z' : LatticeLink (ι → ZMod (L * M)) ι → A)
            (c' : LatticeLink (ι → ZMod M) ι) ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (expField z' * (Unitary.toUnits ∘ V₀)) c' *
            (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (Unitary.toUnits ∘ V₀) c')⁻¹ : Aˣ) : A))) z).comp Dz -
        (fderiv ℂ (fun (z' : LatticeLink (ι → ZMod (L * M)) ι → A)
            (c' : LatticeLink (ι → ZMod M) ι) ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (expField z' * (Unitary.toUnits ∘ V₀)) c' *
            (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (Unitary.toUnits ∘ V₀) c')⁻¹ : Aˣ) : A))) 0).comp D0) δ) c‖ ≤
        2 * Fintype.card ι * (8 * B / r ^ 2 * s) * (∑ l, ‖D0 δ l‖ + ∑ l, ‖(Dz - D0) δ l‖) +
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L + 2 * Fintype.card ι * (C₁' * α)) *
            ∑ l, ‖(Dz - D0) δ l‖ := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', H⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  exact ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', fun M₀ hM₀ hM₀4 M _ hM V₀ α hα hαα₀ hp z s hs0 hs hz
    V _ _ Dz D0 δ ↦
    (H M₀ hM₀ hM₀4).sum_norm_fderiv_pairChart_comp_sub_comp_apply_le hC₁' hM V₀ hα hαα₀ hp hs0
      hs hz Dz D0 δ⟩

variable (A) in
/-- Of CMP 98 Proposition 5 (PDF p. 42) this is the right-hand members of (156) and (157), `< 1 +
2C₁′α₀ + C₃α₁` and `< C₃α₁`, in the form: for `‖Z‖ < e` and a direction carried by one fine link,
every entry at a coarse link is bounded with the constants `Γ`, `C₃` of this statement (at `m = 0`,
after the factor `η^{1-d}` of (138): `Γ (1 + C₃ Γ e/η)` for `1 + 2C₁′α₀ + C₃α₁` and `C₃ Γ² e/η` for
`C₃α₁`, `e = ηα₁`). Not stated: the middle members with `|A|`; the constants `1 + 2C₁′α₀` and `C₃ =
6C₁″`; the pointwise dominations (143), (146)–(147), (149), (154) by `Q_j|δA|`, `Q_j″|δA|` (PDF pp.
39–41) — the bound is the same for every pair of links and says nothing of the support; the
differentiability of the chart at `Z` (the statement bounds `fderiv`, which is `0` where the chart
is not differentiable; under the premises of the bundle it is
`differentiableAt_towerNewCoordC_of_plaquette`). `Γ` is taken at the threshold `α₀` of the bundle,
not at the (52) constant. In (144) and (154) the print applies its `C₁′` at `Ū₀ʲ` without the factor
`L²` that (139) (PDF p. 39) carries with the plain bound (109) (PDF p. 34): no statement here is
"with `1 + 2C₁′α₀`".

**CMP 98 (156), (157) at the carrier's step from the plaquette bound (52) alone, uniform in the
depth** (Proposition 5, PDF p. 42, by the print's route (139)–(155), PDF pp. 39–41, at the root
averages; `IsStepChartAtPlaquette.norm_fderiv_towerNewCoordC_single_le_of_plaquette` at
the instance, with the plaquette bounds of the levels at the print's rate,
`norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_rate`, the product of the level factors
`prod_levelFactor_le_of_rate`, and the new averages of the background from (52),
`towerNewAverageUnits_toUnits_of_fine_plaquette`). WEAKER THAN THE PRINT, said first: ENTRY FORM
FROM THE COLUMN FORM (a direction `δ = Pi.single b w` carried by one fine link, every entry at
most its column sum), in the norm of the algebra; the print's `|A|` is the radius `e > ‖Z‖`, so
the bound by `|A|` itself is not stated (the print's right inequalities `< 1 + 2 C₁′ α₀ + C₃ α₁`,
`< C₃ α₁` are the form at `e = ηα₁`); `L^{K-m} Γ` for the print's `L^{K-m} e^{O(1) α₀}` with
`Γ = exp (4 d C₁′ α₀ / (L (L² - 1)))`, the bundle's `C₁′` (the `C₁′` of (139), PDF p. 39, times
`L³`) and the bundle's `α₀` (the print's `c₃`); `C₃ = 16 d (8 B / r²) L^d / L²` (the print:
`C₃ = 6 C₁″`); no statement "with `1 + 2 C₁′ α₀`"; constants of `d`, `L` and the algebra; the
carrier's conditions of Proposition 2; the carrier's new average (CMP 109 (0.4) with the mean
over its contour family). THE BINDERS: `r, B, α₀, C₁′, a₀, ρ₁` first (so `Γ` and `C₃` are fixed),
then the threshold `M₀`, the torus `N`, the depth `K`, the background `U`, its (52) constant
`a ≤ a₀`, the level `j`, the radius `e`, the field `Z`, the link `b`, the value `w`, the level
`m ∈ [j, K]` and the coarse link `c`. At `m = 0` the print's functional derivative (138) is
`η^{1-d}`, `η = L^{-K}`, times the left sides, and the right sides become
`Γ (1 + C₃ Γ e / η) ‖w‖` and `C₃ Γ² (e / η) ‖w‖`. -/
theorem exists_norm_fderiv_towerNewCoordC_single_le_of_fine_plaquette [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        a * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (j : ℕ) (e : ℝ), 0 < e → e ≤ ρ₁ →
      8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) *
        Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * ((L : ℝ) ^ (K - (j + 1)) *
        Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ r / 4 →
      16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
        ((L : ℝ) ^ (K - (j + 1)) *
          Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) * e) ≤ 1 →
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ‖Z‖ < e →
      ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (w : A) (m : ℕ), j ≤ m → m ≤ K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ‖fderiv ℂ (towerNewCoordC contourFamily U m) Z (Pi.single b w) c‖ ≤
          (((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) *
            Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) *
          (1 + 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
            ((L : ℝ) ^ (K - m) *
              Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) * e)) * ‖w‖ ∧
        ‖(fderiv ℂ (towerNewCoordC contourFamily U m) Z -
            fderiv ℂ (towerNewCoordC contourFamily U m) 0) (Pi.single b w) c‖ ≤
          16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
            ((L : ℝ) ^ (K - m) *
              Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) * e) *
            ((((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) *
              Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * ‖w‖) := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', H⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨a₁, ha₁, Hl⟩ := towerNewAverageUnits_toUnits_of_fine_plaquette (ι := ι) A hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := ⟨_, rfl⟩
  refine ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', min (min α₀ a₁) (1 / (3 * (432 * κ ^ 2 + 1))),
    lt_min (lt_min hα₀ ha₁) (by positivity), ρ₁, hρ₁,
    fun M₀ hM₀ hM₀4 N K _ hN hN' U a ha haa₀ hU j e he0 he h1 h2 h3 Z hZ b w m hjm hmK c ↦ ?_⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ,
      Γ = Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ,
      C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 :=
    ⟨_, rfl⟩
  rw [← hΓ] at h1 h2 h3 ⊢
  rw [← hC₃] at h3 ⊢
  have haα : a ≤ α₀ := haa₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha1 : a ≤ a₁ := haa₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha3 : a ≤ 1 / (3 * (432 * κ ^ 2 + 1)) := haa₀.trans (min_le_right _ _)
  have hκa : 432 * κ ^ 2 * a ≤ 1 / 3 := by
    rw [le_div_iff₀ (by positivity)] at ha3
    nlinarith
  have hκ' : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * a ≤
      1 / 3 := by
    rw [← hκ]
    exact hκa
  have h0 := Hl contourFamily N K hN' U a ha ha1 hU
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, α = fun i ↦ 2 * a * (((L : ℝ) ^ i)⁻¹) ^ 2 := ⟨_, rfl⟩
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ by
    simp only [hαdef]
    exact mul_nonneg (mul_nonneg (by norm_num) ha) (sq_nonneg _)
  have hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m := fun m hjm hmK ↦ by
    have h := norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_rate hL hN' ha hκ' haα hU
      (m := m) (by omega) hmK
    simp only [hαdef]
    exact h
  have hprod : ∀ i, ∏ l ∈ Ico i K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
      (L : ℝ) ^ (K - i) * Γ := fun i ↦ by
    have h := prod_levelFactor_le_of_rate (ι := ι) hL hC₁' ha haα i K
    simp only [hαdef]
    rw [hΓ]
    exact h
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hK₂ : (0 : ℝ) ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    positivity
  have h8 : (0 : ℝ) ≤ 8 * (8 * B / r ^ 2) := mul_nonneg (by norm_num) hK₂
  have h1' : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hprod j) h8) he0.le) h1
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) *
      e ≤ r / 4 :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hprod (j + 1)) (by norm_num : (0 : ℝ) ≤ 2)) he0.le) h2
  have h3' : C₃ * ((∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) *
      e) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hprod (j + 1)) he0.le)
      hC₃0) h3
  obtain ⟨E1, E2⟩ := (H M₀ hM₀ hM₀4).norm_fderiv_towerNewCoordC_single_le_of_plaquette hC₁' hL hN
    U (fun i _ hi ↦ h0 i hi) α hα hlog' he0 he h1' h2' hC₃ h3' hZ b w hjm hmK c
  have hΛ0 : 0 ≤ ∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) :=
    prod_nonneg fun l _ ↦ add_nonneg hL0.le (mul_nonneg (by positivity)
      (mul_nonneg hC₁' (hα0 (l + 1))))
  have hμeq : ∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) =
      (((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ *
        ∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) := by
    rw [prod_mul_distrib, prod_const, Nat.card_Ico, inv_pow]
  rw [hμeq] at E1 E2
  have hΛP := hprod m
  have hD0 : 0 ≤ (((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ := by positivity
  have hw0 := norm_nonneg w
  have k1 := mul_le_mul_of_nonneg_left hΛP hD0
  have k2 := mul_le_mul_of_nonneg_right hΛP he0.le
  have k3 := mul_le_mul_of_nonneg_left k2 hC₃0
  have k4 : 0 ≤ 1 + C₃ * ((∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) *
      e) := by
    have := mul_nonneg hC₃0 (mul_nonneg hΛ0 he0.le)
    linarith
  have k5 := le_trans (mul_nonneg hD0 hΛ0) k1
  refine ⟨E1.trans (mul_le_mul_of_nonneg_right (mul_le_mul k1 (by linarith) k4 k5) hw0),
    E2.trans (mul_le_mul k3 (mul_le_mul_of_nonneg_right k1 hw0)
      (mul_nonneg (mul_nonneg hD0 hΛ0) hw0) (le_trans (mul_nonneg hC₃0 (mul_nonneg hΛ0 he0.le))
        k3))⟩

end LatticeGauge
