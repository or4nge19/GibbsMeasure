/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeConeClose

/-!
# The derivative of the composite read on the backward cone of a link

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (150) (extract D l.337): the derivative of the continued chart,
the bridge (150) differentiated ((153) is the same identity for the remainders `C_j`, not stated
here), READ ON THE BACKWARD CONE of a
link `c₀` of level `j` (at level `m` the links whose two end points have their sites of level `j`
in `{c₀₋, c₀₊}`) with the field bounded ONLY on the cone of the finest level: on the open set of
fields whose links of the finest cone are below `e`, every component of the cone is
differentiable, and its derivative is the chain rule through the CUT of the next level to its cone
(the step at a link reads only its double block, which lies in the cone of the next level).

* `towerNewCoordC_self_apply_of_norm_lt` — the finest level at one link is the field there.
* `IsStepChartAt.differentiableAt_towerNewCoordC_apply_of_cone` — **the components of the cone are
  differentiable, with the chain rule through the cut to the cone**.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The finest level of the continued chart at one link is the field there** (CMP 98 (127), the
composition of no step, read at one link): if `log (exp x) = x` for `‖x‖ < ρ₁` and
`‖W c‖ < ρ₁`, then `z_K(W)(c) = W(c)` (the link form of `towerNewCoordC_self_of_localLog`). -/
theorem towerNewCoordC_self_apply_of_norm_lt {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ρ₁ : ℝ}
    (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (c : LatticeLink (ι → ZMod (towerSize L N K)) ι) (hW : ‖W c‖ < ρ₁) :
    towerNewCoordC F U K W c = W c := by
  have hq : (towerNewAverageUnits F U (expField W * (Unitary.toUnits ∘ U)) K c : A) *
      (((levelFieldN A L N K U K c)⁻¹ : unitary A) : A) = exp (I • W c) := by
    rw [towerNewAverageUnits_self, levelFieldN_self, Pi.mul_apply, Units.val_mul,
      coe_expField, Function.comp_apply, Unitary.val_toUnits_apply, mul_assoc,
      ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, mul_one]
  have hlogc : localLog ℂ A (exp (I • W c)) = I • W c := hρ₁ _ (by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hW)
  simp only [towerNewCoordC]
  rw [hq, hlogc, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The components of the composite on the backward cone of a link are differentiable, with the
chain rule through the cut to the cone** (CMP 98 (150) differentiated, extract D l.337;
AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed).
WEAKER THAN THE PRINT: as `norm_towerNewCoordC_apply_le_of_cone` (the link-smallness of the level
backgrounds and `h0` on the whole level torus; the plaquette premise and the bound of the field
only on the cone); the field is in the OPEN set `‖Z_l‖ < e` on the cone of the finest level. THE
CONE of the link `c₀` of level `j`: at level `m` the links whose two end points have their sites of
level `j` in `{c₀₋, c₀₊}`. Under these premises, `0 < e ≤ ρ₁`, `8 (8 B / r²) Λ_j e ≤ L²` and
`2 Λ_{j+1} e ≤ r / 4`, at every level `m ∈ [j, K]` and every link `c` of the cone of level `m`:
`W ↦ z_m(W)(c)` is differentiable at `Z`, and for `m < K` its derivative is
`δ ↦ T_m′(ẑ)(D̂ δ)(c)`, `T_m` the step at the background of level `m + 1`, `ẑ` the next level
`z_{m+1}(Z)` cut to its cone and `D̂ δ` the derivatives at `Z` of the components of the cone of the
next level, `0` off it (near `Z` the bridge (150) holds at `c` and the step at `c` reads only the
double block of `c`, which lies in the cone, `towerIndex_succ_eq_or_of_torusBlockIndex_eq_or`). -/
theorem differentiableAt_towerNewCoordC_apply_of_cone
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
        (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ A) c).comp
          ((fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1)))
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
              then fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) Z else 0))) := by
  have hr := hS.flat.pos
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlam1 : ∀ l, j ≤ l → l < K →
      1 ≤ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := fun l hjl hlK ↦
    le_add_of_le_of_nonneg hL1 (mul_nonneg (by positivity)
      (mul_nonneg hC (hY (l + 1) (by omega) (by omega)).2.2.2))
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
        exact (hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U h0 Y α hY c₀ hp hρ₁ Z he0.le
          (hcone Z hZ) h1 h2 (m := m + 1) (by omega) hmK l hl).2.2.2
      · simp only [hl, ↓reduceIte, norm_zero]
        exact h2Λ
    have hz : Φ Z ∈ ball 0 r := mem_ball_zero_iff.2 (by linarith)
    have hT : HasFDerivAt (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1)))
        (fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1))) (Φ Z))
        (Φ Z) :=
      (hS.analyticOnNhd (towerSize L N m) hM (Y (m + 1)) hYh hYr _ hz).differentiableAt
        |>.hasFDerivAt
    have hc' := hasFDerivAt_pi'.1 (hT.comp Z hΦd) c
    have hev : (fun W ↦ towerNewCoordC F U m W c) =ᶠ[𝓝 Z] fun W ↦
        (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1)) ∘ Φ) W c :=
      hO.mono fun W hW ↦ ((hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U h0 Y α hY c₀ hp
        hρ₁ W he0.le (hcone W hW) h1 h2 hjm hmK.le c hc).1 hmK).trans
        (hS.stepChartAt_apply_congr hM fun l hl ↦ ⟨rfl, by
          rw [hΦ]
          exact (ite_eq_left_of_eq_true _ _ (eq_true (hdb l hl))).symm⟩)
    refine ⟨hc'.differentiableAt.congr_of_eventuallyEq hev, fun _ ↦ ?_⟩
    rw [hev.fderiv_eq, hc'.fderiv]
    subst hΦ hD
    rfl

end IsStepChartAt

end LatticeGauge
