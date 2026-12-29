/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeCone

/-!
# The closeness (130) on the backward cone of a link; the linear part at a link is local

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (130), (132)–(133), (150) (extract D l.191–221, l.337) and the
first paragraph of §D: the closeness (130) of `IsStepChartAt.norm_towerNewCoordC_sub_le` with the
norms and the plaquette premise restricted to the backward cone of a link `c₀` of level `j`, as in
`IsStepChartAt.norm_towerNewCoordC_apply_le_of_cone`. STILL ON THE WHOLE LEVEL TORUS: the
link-smallness of the level backgrounds and the averages of the background (`h0`). NOT STATED
HERE: the column form (149) on the cone (the derivative of the composite read on the cone); its
first ingredient is the locality of the linear part of one step at a link,
`IsStepChartAt.fderiv_stepChartAt_zero_apply_congr`.

* `IsStepChartAt.fderiv_stepChartAt_zero_apply_congr` — the linear part `T′(0) w` at a link `c`
  reads `w` only on the double block of `c`.
* `IsStepChartAt.norm_towerNewCoordC_apply_sub_le_of_cone` — **the closeness (130) on the cone**.
* `exists_norm_towerNewCoordC_apply_sub_le_of_cone` — the instance at the step of (0.4).
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L]

/-- **The linear part of the chart at a link reads the direction only on the double block** (CMP 98
§D, first paragraph, for the derivative; AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y`
Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed). For a step with the bundle, a torus `M ≥ M₀`, a Hermitian `Y`
with `‖Y‖ ≤ r₀`, a coarse link `c` and directions `w`, `w′` equal on `B(c₋) ∪ B(c₊)`:
`T′(0) w (c) = T′(0) w′ (c)`, `T = stepChartAt S M Y` (by (s3) along the lines `t ↦ t w`,
`t ↦ t w′`). -/
theorem fderiv_stepChartAt_zero_apply_congr
    {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
    {r B r₀ C₁' : ℝ} (hS : IsStepChartAt L M₀ S r B r₀ C₁') {M : ℕ} [NeZero M] (hM : M₀ ≤ M)
    {Y : LatticeLink (ι → ZMod (L * M)) ι → A} (hY : fieldStar Y = Y) (hYr : ‖Y‖ ≤ r₀)
    (c : LatticeLink (ι → ZMod M) ι) {w w' : LatticeLink (ι → ZMod (L * M)) ι → A}
    (h : ∀ l ∈ LargeField.doubleBlockLinks L M c, w l = w' l) :
    fderiv ℂ (stepChartAt S M Y) 0 w c = fderiv ℂ (stepChartAt S M Y) 0 w' c := by
  have hT : HasFDerivAt (stepChartAt S M Y) (fderiv ℂ (stepChartAt S M Y) 0) 0 :=
    (hS.analyticOnNhd M hM Y hY hYr 0 (mem_ball_self hS.flat.pos)).differentiableAt.hasFDerivAt
  have hline : ∀ v : LatticeLink (ι → ZMod (L * M)) ι → A,
      HasDerivAt (fun t : ℂ ↦ stepChartAt S M Y (t • v) c)
        (fderiv ℂ (stepChartAt S M Y) 0 v c) 0 := by
    intro v
    have h1 : HasDerivAt (fun t : ℂ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have h2 : HasFDerivAt (stepChartAt S M Y) (fderiv ℂ (stepChartAt S M Y) 0)
        ((0 : ℂ) • v) := by
      rw [zero_smul]
      exact hT
    exact (hasDerivAt_pi.1 (h2.comp_hasDerivAt (0 : ℂ) h1)) c
  have heq : (fun t : ℂ ↦ stepChartAt S M Y (t • w) c) =
      fun t ↦ stepChartAt S M Y (t • w') c := by
    funext t
    exact hS.stepChartAt_apply_congr hM fun l hl ↦ ⟨rfl, by simp only [Pi.smul_apply, h l hl]⟩
  have hw := hline w
  rw [heq] at hw
  exact hw.unique (hline w')


variable {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The composite T2-1′ on the backward cone of a link: the closeness (130), and (133) at the
coarsest level** (CMP 98 (130), (132)–(133), (150), extract D l.191–221, l.337; AT LINK-SMALL
BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all
`V₀` with the plaquette bound (109); the regular-background form is owed). WEAKER THAN THE PRINT:
as `IsStepChartAt.norm_towerNewCoordC_apply_le_of_cone` (link-smallness of the level backgrounds
and `h0` on the whole level tori; norms and plaquette premise on the cone of `c₀`); the print's
`e^{O(1)(⋯)α₀} 4 C₁ (L^j + ⋯ + L) η α₁²` (times `L^j η`) is `2 (8 B / r²) Λ_m² e²`, the same
scale `L^{-2m}` after the rescaling by `η = L^{-K}` with a factor depending on `L` only. Under the
premises of `norm_towerNewCoordC_apply_le_of_cone`, for a chain `b` of the level linear parts on
the cone (`b_K = Z` on the cone of level `K`, `b_m(c) = T_m′(0) b_{m+1} (c)` on the cone of level
`m`, `T_m` the step at the background of level `m + 1`; every chain of
`norm_towerNewCoordC_sub_le` is one), every link `c` of the cone of level `m ∈ [j, K]` has
`‖z_m(c) − b_m(c)‖ ≤ 2 (8 B / r²) Λ_m² e²`. -/
theorem norm_towerNewCoordC_apply_sub_le_of_cone
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m)
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hp : ∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
        towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {e : ℝ} (he0 : 0 ≤ e)
    (hZ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖Z l‖ ≤ e ∧ ‖Z l‖ < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    (b : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A)
    (hbK : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      b K l = Z l)
    (hb : ∀ m', j ≤ m' → m' < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m')) ι,
      ((towerIndex L N m' j c.site = c₀.site ∨
        towerIndex L N m' j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m' j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m' j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      b m' c = fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m')
        (Y (m' + 1))) 0 (b (m' + 1)) c)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hc : (towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) :
    ‖towerNewCoordC F U m Z c - b m c‖ ≤ 2 * (8 * B / r ^ 2) *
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
      (mul_nonneg hC (hY (l + 1) (by omega) (by omega)).2.2.2))
  have hlam1 : ∀ l, j ≤ l → l < K → 1 ≤ lam l := fun l hjl hlK ↦ by
    linarith [hlamL l hjl hlK]
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, lam l) * e ≤ r / 4 := by
    simp only [hlam]
    exact h2
  have key : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ‖towerNewCoordC F U m Z c - b m c‖ ≤
        2 * (8 * B / r ^ 2) * (∏ l ∈ Ico m K, lam l) ^ 2 * e ^ 2 := by
    intro m hjm hmK
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _ c hc
      obtain ⟨-, hZρc⟩ := hZ c hc.1 hc.2
      have hq : (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) K c : A) *
          (((levelFieldN A L N K U K c)⁻¹ : unitary A) : A) = exp (I • Z c) := by
        rw [towerNewAverageUnits_self, levelFieldN_self, Pi.mul_apply, Units.val_mul,
          coe_expField, Function.comp_apply, Unitary.val_toUnits_apply, mul_assoc,
          ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, mul_one]
      have hlogc : localLog ℂ A (exp (I • Z c)) = I • Z c := hρ₁ _ (by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact hZρc)
      have hzK : towerNewCoordC F U K Z c = Z c := by
        simp only [towerNewCoordC]
        rw [hq, hlogc, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
      rw [hzK, hbK c hc.1 hc.2, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK₂) (sq_nonneg _)) (sq_nonneg e)
    | of_succ m hmK ih =>
      intro hjm c hc
      obtain ⟨-, hYh, hYr, hα⟩ := hY (m + 1) (by omega) hmK
      have hM : M₀ ≤ towerSize L N m := hN.trans (by
        rw [towerSize_eq]
        exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
      have hdb : ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c,
          ((towerIndex L N (m + 1) j l.site = c₀.site ∨
            towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
            towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
              c₀.site + Pi.single c₀.dir 1)) := fun l hl ↦ by
        simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ,
          true_and] at hl
        exact ⟨towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc hl.1,
          towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc hl.2⟩
      have hbrc := (hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U h0 Y α hY c₀ hp hρ₁ Z he0
        hZ h1 h2 hjm hmK.le c hc).1 hmK
      have hgr : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
          l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c →
          ‖towerNewCoordC F U (m + 1) Z l‖ ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e :=
        fun l hl ↦ by
          simp only [hlam]
          exact (hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U h0 Y α hY c₀ hp hρ₁ Z he0
            hZ h1 h2 (m := m + 1) (by omega) hmK l (hdb l hl)).2.2.2
      obtain ⟨zt, hzt⟩ : ∃ zt : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A,
          zt = fun l ↦ if l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c then
            towerNewCoordC F U (m + 1) Z l else 0 := ⟨_, rfl⟩
      obtain ⟨bt, hbt⟩ : ∃ bt : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A,
          bt = fun l ↦ if l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c then
            b (m + 1) l else 0 := ⟨_, rfl⟩
      have hzt_eq : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
          l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c →
          zt l = towerNewCoordC F U (m + 1) Z l := fun l hl ↦ by
        simp only [hzt]
        split_ifs with h
        · rfl
        · exact absurd hl h
      have hbt_eq : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
          l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c → bt l = b (m + 1) l :=
        fun l hl ↦ by
          simp only [hbt]
          split_ifs with h
          · rfl
          · exact absurd hl h
      have hΛs : ∏ l ∈ Ico m K, lam l = lam m * ∏ l ∈ Ico (m + 1) K, lam l :=
        prod_eq_prod_Ico_succ_bot hmK lam
      have hΛ0 : 0 ≤ ∏ l ∈ Ico (m + 1) K, lam l := prod_nonneg fun l hl ↦ by
        obtain ⟨hl1, hl2⟩ := mem_Ico.1 hl
        linarith [hlam1 l (by omega) hl2]
      have h2Λ : 0 ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e :=
        mul_nonneg (mul_nonneg (by norm_num) hΛ0) he0
      have hD0 : 0 ≤ 2 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK₂) (sq_nonneg _)) (sq_nonneg e)
      have hzt1 : ‖zt‖ ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e := by
        refine (pi_norm_le_iff_of_nonneg h2Λ).2 fun l ↦ ?_
        simp only [hzt]
        split_ifs with hl
        · exact hgr l hl
        · rw [norm_zero]
          exact h2Λ
      have hdiff : ‖zt - bt‖ ≤ 2 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2 := by
        refine (pi_norm_le_iff_of_nonneg hD0).2 fun l ↦ ?_
        rw [Pi.sub_apply]
        simp only [hzt, hbt]
        split_ifs with hl
        · exact ih (by omega) l (hdb l hl)
        · rw [sub_zero, norm_zero]
          exact hD0
      have hx : 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e ≤ r / 4 := by
        have h5 := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j + 1) (b := m + 1) (by omega)
          (by omega)
        have h6 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0
        linarith
      have hbr' : stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1))
          (towerNewCoordC F U (m + 1) Z) c =
          stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1)) zt c :=
        hS.stepChartAt_apply_congr hM fun l hl ↦ ⟨rfl, (hzt_eq l hl).symm⟩
      have hbm : b m c = fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m)
          (Y (m + 1))) 0 bt c :=
        (hb m hjm hmK c hc).trans
          (hS.fderiv_stepChartAt_zero_apply_congr hM hYh hYr c fun l hl ↦ (hbt_eq l hl).symm)
      have hstep := norm_apply_sub_le_of_lineSumKernelBound_at hr
        (hS.analyticOnNhd (towerSize L N m) hM (Y (m + 1)) hYh hYr)
        (hS.norm_le (towerSize L N m) hM (Y (m + 1)) hYh hYr)
        (stepChartAt_zero_right _ (towerSize L N m) (Y (m + 1))) (mul_nonneg hC hα) c
        (fun w ↦ hS.norm_fderiv_le (towerSize L N m) hM (Y (m + 1)) hYh hYr c (α (m + 1)) hα
          (fun p hpc ↦ hp (m + 1) (by omega) hmK p fun x hx ↦
            towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc (hpc x hx)) w)
        (b := bt) hzt1 hx
      have hlm : (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (m + 1)) = lam m := by
        simp only [hlam]
      rw [hlm] at hstep
      have hxm : ‖towerNewCoordC F U m Z c - b m c‖ ≤ lam m * ‖zt - bt‖ +
          8 * B / r ^ 2 * (2 * (∏ l ∈ Ico (m + 1) K, lam l) * e) ^ 2 := by
        rw [hbrc, hbr', hbm]
        exact hstep
      rw [hΛs]
      exact closeness_le_of_step (by linarith [hlamL m hjm hmK]) hK₂ hdiff hxm
  have hk := key m hjm hmK c hc
  subst hlam
  exact hk

end IsStepChartAt

variable (A) in
/-- **The closeness (130) on the backward cone of a link, for the step of (0.4), constants before
the threshold and the torus** (CMP 98 (130), (132)–(133), (150), extract D l.191–221, l.337, on the
print's contours `contourFamily`, CMP 109 (0.4); AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`,
`Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed). WEAKER THAN THE PRINT: as
`IsStepChartAt.norm_towerNewCoordC_apply_sub_le_of_cone` and
`exists_norm_towerNewCoordC_apply_le_of_cone` (the loops of `U` bounded on every link of the levels
`j ≤ i < K`). BINDERS: `r, B, r₀, C₁′, ρ₁` are chosen first, then the threshold `M₀`, the torus `N`
and the depth `K`, the background `U`, the loop ball `ρ`, the level `j`, the level backgrounds `Y`,
`α`, the link `c₀`, the field `Z`, its bound `e` and the chain `b`: the constants do not depend on
`M₀`, `N`, `K`, `U`, `c₀`, `Z` or `b`. For `2 ≤ L` and finite-dimensional `A`: at every level
`m ∈ [j, K]` and every link `c` of the cone of `c₀` of level `m`,
`‖z_m(c) − b_m(c)‖ ≤ 2 (8 B / r²) Λ_m² e²` for every chain `b` of the level linear parts on the
cone. -/
theorem exists_norm_towerNewCoordC_apply_sub_le_of_cone [FiniteDimensional ℂ A] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) :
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
        fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m) →
      ∀ c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      (∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m) →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (e : ℝ), 0 ≤ e →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖Z l‖ ≤ e ∧ ‖Z l‖ < ρ₁) →
      8 * (8 * B / r ^ 2) *
        (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
        r / 4 →
      ∀ b : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        b K l = Z l) →
      (∀ m', j ≤ m' → m' < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m')) ι,
        ((towerIndex L N m' j c.site = c₀.site ∨
          towerIndex L N m' j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m' j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m' j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        b m' c = fderiv ℂ (stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m')
          (Y (m' + 1))) 0 (b (m' + 1)) c) →
      ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ‖towerNewCoordC contourFamily U m Z c - b m c‖ ≤ 2 * (8 * B / r ^ 2) *
          (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) ^ 2 * e ^ 2 := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', H⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  refine ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', ρ₁, hρ₁, fun M₀ hM₀ hM₀4 N K _ hN U ρ hρ harg j
    hloops Y α hY c₀ hp Z e he hZ h1 h2 b hbK hb m hjm hmK c hc ↦ ?_⟩
  have h0 := towerNewAverageUnits_toUnits_of_loops contourFamily U hρ harg hloops
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  exact (H M₀ hM₀ hM₀4).norm_towerNewCoordC_apply_sub_le_of_cone hC₁' hL hN U h0 Y α hY c₀ hp
    hlog' Z he hZ h1 h2 b hbK hb hjm hmK c hc

end LatticeGauge
