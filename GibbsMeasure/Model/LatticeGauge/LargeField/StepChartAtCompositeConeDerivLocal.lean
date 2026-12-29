/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeConeDeriv
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeConeLocal

/-!
# The derivative of the composite on the backward cone of a link, with every premise on the cone

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (150) (extract D l.337) differentiated, read on the backward
cone of a link `c₀` of level `j`, with the level backgrounds link-small and the new averages of
the background equal to its averages ONLY at the links of the cone (the premises of
`IsStepChartAt.norm_towerNewCoordC_apply_le_of_cone_of_local`). The derivative of a component of
the cone is the chain rule through the COMPONENT `z ↦ T_m(z)(c)` of the step at the background
of the next level: the chart at `c` reads the background on the double block of `c` only, and is
analytic there through the background cut to that double block (`exists_cut_doubleBlock`); the
whole-torus derivative of `T_m` at a background small only on the cone is not used.

* `IsStepChartAt.differentiableAt_towerNewCoordC_apply_of_cone_of_local` — the components of the
  cone are differentiable, with the chain rule through the components of the step.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The components of the composite on the backward cone of a link are differentiable, with the
chain rule through the components of the step, every premise on the cone** (CMP 98 (150)
differentiated, extract D l.337; AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian,
`‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed — here `Y_m` is Hermitian with `‖Y_m l‖ ≤ r₀` at the links `l` of
the cone only). WEAKER THAN THE PRINT: as `norm_towerNewCoordC_apply_le_of_cone_of_local` (every
level background `exp (i Y_m)` link-small at the links of the cone of level `m`, the print: the
plaquette bound (109) only; `α_m` a free premise, one number per level); the field is in the OPEN
set `‖Z_l‖ < e` on the cone of the finest level. THE CONE of the link `c₀` of level `j`: at level
`m` the links whose two end points have their sites of level `j` in `{c₀₋, c₀₊}`. Under the
premises of `norm_towerNewCoordC_apply_le_of_cone_of_local` (`h0` and the link-smallness on the
cone), `0 < e ≤ ρ₁`, `8 (8 B / r²) Λ_j e ≤ L²` and `2 Λ_{j+1} e ≤ r / 4`, at every level
`m ∈ [j, K]` and every link `c` of the cone of level `m`: `W ↦ z_m(W)(c)` is differentiable at
`Z`, and for `m < K` its derivative is `δ ↦ t_c′(ẑ)(D̂ δ)`, `t_c = (z ↦ T_m(z)(c))` the component at
`c` of the step at the background `Y_{m+1}`, `ẑ` the next level `z_{m+1}(Z)` cut to its cone and
`D̂ δ` the derivatives at `Z` of the components of the cone of the next level, `0` off it (the
component `t_c` is the one of the step at the background cut to the double block of `c`, which is
link-small on the whole torus, field (s3) and `exists_cut_doubleBlock`). -/
theorem differentiableAt_towerNewCoordC_apply_of_cone_of_local
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (h0 : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      towerNewAverageUnits F U (Unitary.toUnits ∘ U) m c =
        Unitary.toUnits (levelFieldN A L N K U m c))
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, j < m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j l.site = c₀.site ∨
          towerIndex L N m j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      Unitary.toUnits (levelFieldN A L N K U m l) = expField (Y m) l ∧
        star (Y m l) = Y m l ∧ ‖Y m l‖ ≤ r₀)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m)
    (hp : ∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
        towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he0 : 0 < e)
    (he : e ≤ ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A}
    (hZ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖Z l‖ < e)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hc : (towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) :
    DifferentiableAt ℂ (fun W ↦ towerNewCoordC F U m W c) Z ∧
      (m < K → fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) Z =
        (fderiv ℂ (fun z ↦ stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1))
            z c)
          (fun l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι ↦
            if (towerIndex L N (m + 1) j l.site = c₀.site ∨
                towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
              (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                  c₀.site + Pi.single c₀.dir 1)
            then towerNewCoordC F U (m + 1) Z l else 0)).comp
          (ContinuousLinearMap.pi fun l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι ↦
            if (towerIndex L N (m + 1) j l.site = c₀.site ∨
                towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
              (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                  c₀.site + Pi.single c₀.dir 1)
            then fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) Z else 0)) := by
  have hr := hS.flat.pos
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlam1 : ∀ l, j ≤ l → l < K →
      1 ≤ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := fun l hjl hlK ↦
    le_add_of_le_of_nonneg hL1 (mul_nonneg (by positivity)
      (mul_nonneg hC (hα (l + 1) (by omega) (by omega))))
  have hO : ∀ᶠ W in 𝓝 Z, ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖W l‖ < e := by
    refine Filter.eventually_all.2 fun l ↦ ?_
    by_cases hl : (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)
    · have hopen : IsOpen {W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A | ‖W l‖ < e} :=
        isOpen_lt (continuous_norm.comp (continuous_apply l)) continuous_const
      filter_upwards [hopen.mem_nhds (by exact hZ l hl.1 hl.2)] with W hW _ _
      exact hW
    · exact Filter.Eventually.of_forall fun W h1 h2 ↦ absurd ⟨h1, h2⟩ hl
  have hcone : ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖W l‖ < e) →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖W l‖ ≤ e ∧ ‖W l‖ < ρ₁ := fun W hW l h1 h2 ↦
    ⟨(hW l h1 h2).le, (hW l h1 h2).trans_le he⟩
  revert hjm c
  induction hmK using Nat.decreasingInduction with
  | self =>
    intro _ c hc
    refine ⟨?_, fun h ↦ absurd h (lt_irrefl K)⟩
    have hev : (fun W ↦ towerNewCoordC F U K W c) =ᶠ[𝓝 Z] fun W ↦ W c :=
      hO.mono fun W hW ↦ towerNewCoordC_self_apply_of_norm_lt F U hρ₁ W c
        ((hW c hc.1 hc.2).trans_le he)
    exact (hasFDerivAt_apply c Z).differentiableAt.congr_of_eventuallyEq hev
  | of_succ m hmK ih =>
    intro hjm c hc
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
    obtain ⟨Y', hY's, hY'r, hY'e⟩ := exists_cut_doubleBlock c (Y (m + 1)) hS.pos_r₀.le
      fun l hl ↦ (hY (m + 1) (by omega) hmK l (hdb l hl)).2
    have hcomp : (fun z ↦ stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1))
        z c) = fun z ↦ stepChartAt (stepNewAverageUnits F L) (towerSize L N m) Y' z c :=
      funext fun z ↦ hS.stepChartAt_apply_congr hM fun l hl ↦ ⟨(hY'e l hl).symm, rfl⟩
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →
        LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A,
        Φ = fun W l ↦ if (towerIndex L N (m + 1) j l.site = c₀.site ∨
            towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
            towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
              c₀.site + Pi.single c₀.dir 1)
          then towerNewCoordC F U (m + 1) W l else 0 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A),
        D = ContinuousLinearMap.pi fun l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι ↦
          if (towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1)
          then fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) Z else 0 := ⟨_, rfl⟩
    have hΦd : HasFDerivAt Φ D Z := by
      rw [hΦ, hD]
      refine hasFDerivAt_pi.2 fun l ↦ ?_
      by_cases hl : (towerIndex L N (m + 1) j l.site = c₀.site ∨
          towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
            c₀.site + Pi.single c₀.dir 1)
      · simp only [hl, and_self, ↓reduceIte]
        exact (ih (by omega) l hl).1.hasFDerivAt
      · simp only [hl, ↓reduceIte]
        exact hasFDerivAt_const _ _
    have hΛ1 : 2 * (∏ l ∈ Ico (m + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) *
        e ≤ r / 4 := by
      have h5 := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j + 1) (b := m + 1) (by omega)
        (by omega)
      have h6 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0.le
      linarith
    have hΦZ : ‖Φ Z‖ ≤ 2 * (∏ l ∈ Ico (m + 1) K,
        ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e := by
      have h2Λ : 0 ≤ 2 * (∏ l ∈ Ico (m + 1) K,
          ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e :=
        mul_nonneg (mul_nonneg (by norm_num) (prod_nonneg fun l hl ↦ by
          obtain ⟨hl1, hl2⟩ := mem_Ico.1 hl
          linarith [hlam1 l (by omega) hl2])) he0.le
      refine (pi_norm_le_iff_of_nonneg h2Λ).2 fun l ↦ ?_
      rw [hΦ]
      by_cases hl : (towerIndex L N (m + 1) j l.site = c₀.site ∨
          towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
            c₀.site + Pi.single c₀.dir 1)
      · simp only [hl, and_self, ↓reduceIte]
        exact (hS.norm_towerNewCoordC_apply_le_of_cone_of_local hC hL hN U c₀ h0 Y α hY hα hp
          hρ₁ Z he0.le (hcone Z hZ) h1 h2 (m := m + 1) (by omega) hmK l hl).2.2.2
      · simp only [hl, ↓reduceIte, norm_zero]
        exact h2Λ
    have hz : Φ Z ∈ ball 0 r := mem_ball_zero_iff.2 (by linarith)
    have hcompD : DifferentiableAt ℂ (fun z ↦ stepChartAt (stepNewAverageUnits F L)
        (towerSize L N m) (Y (m + 1)) z c) (Φ Z) := by
      rw [hcomp]
      exact differentiableAt_pi.1
        ((hS.analyticOnNhd (towerSize L N m) hM Y' hY's hY'r _ hz).differentiableAt) c
    have hc' := hcompD.hasFDerivAt.comp Z hΦd
    have hev : (fun W ↦ towerNewCoordC F U m W c) =ᶠ[𝓝 Z] fun W ↦
        ((fun z ↦ stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1)) z c) ∘
          Φ) W :=
      hO.mono fun W hW ↦ ((hS.norm_towerNewCoordC_apply_le_of_cone_of_local hC hL hN U c₀ h0 Y
        α hY hα hp hρ₁ W he0.le (hcone W hW) h1 h2 hjm hmK.le c hc).1 hmK).trans
        (hS.stepChartAt_apply_congr hM fun l hl ↦ ⟨rfl, by
          rw [hΦ]
          exact (ite_eq_left_of_eq_true _ _ (eq_true (hdb l hl))).symm⟩)
    refine ⟨hc'.differentiableAt.congr_of_eventuallyEq hev, fun _ ↦ ?_⟩
    rw [hev.fderiv_eq, hc'.fderiv]
    subst hΦ hD
    rfl

end IsStepChartAt

end LatticeGauge
