/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteCone
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeConeColumn

/-!
# The derivative of the composite on the backward cone of a link at plaquette-bounded backgrounds

T. Bałaban, CMP 98 (1985) 17, §D, (150) differentiated, PDF p. 40, at the root averages
`levelFieldN U m` with the plaquette bound (109) read on the backward cone of a link `c₀` of level
`j` (the links of level `m` whose end points have their sites of level `j` in `{c₀₋, c₀₊}`): no
logarithm of the backgrounds, no smallness of their links, every premise on the cone.

* `IsStepChartAtPlaquette.differentiableAt_towerNewCoordC_apply_of_cone` — the components of the
  cone are differentiable, with the chain rule through the chart at the link.
* `IsStepChartAtPlaquette.fderiv_towerNewCoordC_apply_zero_apply_eq_of_cone` — the chain (150) of
  the linear parts at `0` on the cone.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge.IsStepChartAtPlaquette

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B α₀ C₁' : ℝ}

/-- **The components of the composite on the backward cone of a link are differentiable, with the
chain rule through the chart at the link** (CMP 98 (150) differentiated, PDF p. 40). Under the
premises of `norm_towerNewCoordC_apply_le_of_cone` with `0 < e ≤ ρ₁` and the field in the OPEN
set `‖Z_l‖ < e` on the cone of the finest level, at every level `m ∈ [j, K]` and every link `c`
of the cone of level `m`: `W ↦ z_m(W)(c)` is differentiable at `Z`, and for `m < K` its
derivative is `δ ↦ Q′(V₀, ẑ, c)(D̂ δ)`, `Q(V₀, ·, c)` the chart (121) at `c` at the root average
`V₀ = levelFieldN U (m + 1)`, `ẑ` the next level `z_{m+1}(Z)` cut to its cone and `D̂ δ` the
derivatives at `Z` of the components of the cone of the next level, `0` off it. -/
theorem differentiableAt_towerNewCoordC_apply_of_cone
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (h0 : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      towerNewAverageUnits F U (Unitary.toUnits ∘ U) m c =
        Unitary.toUnits (levelFieldN A L N K U m c))
    (α : ℕ → ℝ)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m)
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
        (fderiv ℂ (fun a : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A ↦
            -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (expField a * (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
              (stepNewAverageUnits F L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A)))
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
      (mul_nonneg hC (hα (l + 1) (by omega) (by omega)).1))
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
    obtain ⟨-, hαα, hp⟩ := hα (m + 1) (by omega) hmK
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
    have hpc : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + 1))) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L (towerSize L N m) x = c.site ∨
          torusBlockIndex L (towerSize L N m) x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1)) p :
          unitary A) : A) - 1‖ ≤ α₀ := fun p hpx ↦
      (hp p fun x hx ↦ towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc
        (hpx x hx)).trans hαα
    obtain ⟨g, hg⟩ : ∃ g : (LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A) → A,
        g = fun a ↦ -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (expField a * (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
          (stepNewAverageUnits F L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A)) := ⟨_, rfl⟩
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
        exact (hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U c₀ h0 α hα hρ₁ Z he0.le
          (hcone Z hZ) h1 h2 (m := m + 1) (by omega) hmK l hl).2.2.2
      · simp only [hl, ↓reduceIte, norm_zero]
        exact h2Λ
    have hz : Φ Z ∈ ball 0 r := mem_ball_zero_iff.2 (by linarith)
    have hT : HasFDerivAt g (fderiv ℂ g (Φ Z)) (Φ Z) := by
      rw [hg]
      exact (hS.analyticOnNhd (towerSize L N m) hM (levelFieldN A L N K U (m + 1)) c hpc _
        hz).differentiableAt.hasFDerivAt
    have hc' := hT.comp Z hΦd
    have hΦl : ∀ W, ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
        l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c →
        towerNewCoordC F U (m + 1) W l = Φ W l := fun W l hl ↦ by
      rw [hΦ]
      exact (ite_eq_left_of_eq_true _ _ (eq_true (hdb l hl))).symm
    have hVW : ∀ W, ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
        l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c →
        (expField (towerNewCoordC F U (m + 1) W) *
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) l =
        (expField (Φ W) * (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) l :=
      fun W l hl ↦ by
        simp only [Pi.mul_apply]
        congr 1
        exact Units.ext (by simp only [coe_expField, hΦl W l hl])
    have hev : (fun W ↦ towerNewCoordC F U m W c) =ᶠ[𝓝 Z] g ∘ Φ := hO.mono fun W hW ↦ by
      have hb := (hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U c₀ h0 α hα hρ₁ W he0.le
        (hcone W hW) h1 h2 hjm hmK.le c hc).1 hmK
      have hSe : stepNewAverageUnits F L (towerSize L N m)
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
          (expField (towerNewCoordC F U (m + 1) W) *
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c =
          stepNewAverageUnits F L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (expField (Φ W) * (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c :=
        hS.congr (towerSize L N m) hM _ _ _ _ c fun l hl ↦ ⟨rfl, hVW W l hl⟩
      change towerNewCoordC F U m W c = g (Φ W)
      rw [hb, hSe, hg]
      exact rfl
    refine ⟨hc'.differentiableAt.congr_of_eventuallyEq hev,
      fun _ ↦ hev.fderiv_eq.trans (hc'.fderiv.trans ?_)⟩
    subst hΦ hD hg
    rfl

/-- **The chain (150) of the linear parts at `0` on the backward cone of a link** (CMP 98 (150)
differentiated at `0`, PDF p. 40): under the premises of
`differentiableAt_towerNewCoordC_apply_of_cone`, at every level `m ∈ [j, K)` and every link `c` of
the cone of level `m`, `a_m(c) v = Q′(V₀, 0, c)(l ↦ a_{m+1}(l) v)`, `a_m(c)` the derivative at `0`
of `W ↦ z_m(W)(c)` and `Q(V₀, ·, c)` the chart (121) at `c` at `V₀ = levelFieldN U (m + 1)`. -/
theorem fderiv_towerNewCoordC_apply_zero_apply_eq_of_cone
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (h0 : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      towerNewAverageUnits F U (Unitary.toUnits ∘ U) m c =
        Unitary.toUnits (levelFieldN A L N K U m c))
    (α : ℕ → ℝ)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he0 : 0 < e)
    (he : e ≤ ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {m : ℕ} (hjm : j ≤ m) (hmK : m < K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hc : (towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1))
    (v : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0 v =
      fderiv ℂ (fun a : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A ↦
          -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
              (expField a * (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
            (stepNewAverageUnits F L (towerSize L N m)
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) 0
        (fun l ↦ fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 v) := by
  have hr := hS.flat.pos
  have hρ0 : 0 < ρ₁ := he0.trans_le he
  obtain ⟨-, hαα, hp⟩ := hα (m + 1) (by omega) hmK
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
  have hpc : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + 1))) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L (towerSize L N m) x = c.site ∨
        torusBlockIndex L (towerSize L N m) x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1)) p :
        unitary A) : A) - 1‖ ≤ α₀ := fun p hpx ↦
    (hp p fun x hx ↦ towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc
      (hpx x hx)).trans hαα
  have hd := (hS.differentiableAt_towerNewCoordC_apply_of_cone hC hL hN U c₀ h0 α hα hρ₁ he0 he
    h1 h2 (Z := 0) (fun l _ _ ↦ by simpa using he0) hjm hmK.le c hc).2 hmK
  have hΦ0 : (fun l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι ↦
      if (towerIndex L N (m + 1) j l.site = c₀.site ∨
          towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
            c₀.site + Pi.single c₀.dir 1)
      then towerNewCoordC F U (m + 1) 0 l else 0) = 0 := by
    funext l
    by_cases hl : (towerIndex L N (m + 1) j l.site = c₀.site ∨
        towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
          c₀.site + Pi.single c₀.dir 1)
    · simp only [hl, and_self, ↓reduceIte, Pi.zero_apply]
      have hg := (hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U c₀ h0 α hα hρ₁ 0 le_rfl
        (fun l' _ _ ↦ ⟨by simp, by simpa using hρ0⟩) (by rw [mul_zero]; positivity)
        (by rw [mul_zero]; linarith) (m := m + 1) (by omega) hmK l hl).2.2.2
      rw [mul_zero] at hg
      exact norm_le_zero_iff.1 hg
    · simp only [hl, ↓reduceIte, Pi.zero_apply]
  have hDv : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
      l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c →
      (ContinuousLinearMap.pi fun l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι ↦
          if (towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1)
          then fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 else 0) v l =
        fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 v := fun l hl ↦ by
    simp only [ContinuousLinearMap.pi_apply]
    exact congrArg (fun T : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] A ↦ T v)
      (ite_eq_left (hdb l hl))
  have h3 := DFunLike.congr_fun hd v
  rw [hΦ0, ContinuousLinearMap.comp_apply] at h3
  refine h3.trans ?_
  exact hS.fderiv_pairChart_zero_apply_congr hM (levelFieldN A L N K U (m + 1)) c hpc
    fun l hl ↦ hDv l hl

end LatticeGauge.IsStepChartAtPlaquette

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.differentiableAt_towerNewCoordC_apply_of_cone' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.differentiableAt_towerNewCoordC_apply_of_cone

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.fderiv_towerNewCoordC_apply_zero_apply_eq_of_cone' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.fderiv_towerNewCoordC_apply_zero_apply_eq_of_cone
