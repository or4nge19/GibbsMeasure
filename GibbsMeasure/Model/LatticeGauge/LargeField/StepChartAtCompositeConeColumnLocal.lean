/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeConeDerivLocal
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeConeColumn

/-!
# The composite in column form on the backward cone of a link, with every premise on the cone

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (149), (153)–(156) (extract D l.329–375), Proposition 5, read on
the backward cone of a link `c₀` of level `j`, with the level backgrounds link-small and the new
averages of the background equal to its averages ONLY at the links of the cone (the premises of
`IsStepChartAt.norm_towerNewCoordC_apply_le_of_cone_of_local`). At each link `c` of the cone the
step is read through its component at `c`, which is the component of the step at the background
cut to the double block of `c` (`exists_cut_doubleBlock`): (148) and (139) are used at that cut
background, with the plaquettes of the double block (`plaquetteHolonomy_expField_congr_of_corners`).

* `IsStepChartAt.sum_norm_fderiv_towerNewCoordC_apply_le_of_cone_of_local` — the column bounds of
  the linear part and of the remainder over the cone.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The composite T2-5′ in column form on the backward cone of a link, every premise on the
cone** (CMP 98 (149), (153)–(156), extract D l.329–375, Proposition 5, at the level backgrounds;
AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed —
here `Y_m` is Hermitian with `‖Y_m l‖ ≤ r₀` at the links `l` of the cone only). WEAKER THAN THE
PRINT: as `sum_norm_fderiv_towerNewCoordC_apply_le_of_cone` (the column form, not the pointwise
domination by `Q″_{j+1} |δA|` of (154) nor the entry bound (157); `C₃ = 16 d (8 B / r²) L^d / L²`
against the print's `6 C₁″`; (155) is the premise `C₃ Λ_{j+1} e ≤ 1`) and as
`norm_towerNewCoordC_apply_le_of_cone_of_local` (every level background link-small at the links
of the cone, the print: the plaquette bound (109) only; `α_m` a free premise, one number per
level). THE CONE of the link `c₀` of level `j`: at level `m` the links whose two end points have
their sites of level `j` in `{c₀₋, c₀₊}`. Under the premises of
`norm_towerNewCoordC_apply_le_of_cone_of_local` (`h0` and the link-smallness on the cone, the
plaquettes of the cone), `0 < e ≤ ρ₁`, `8 (8 B / r²) Λ_j e ≤ L²`, `2 Λ_{j+1} e ≤ r / 4`,
`C₃ Λ_{j+1} e ≤ 1` and `‖Z_l‖ < e` on the cone of the finest level, for every fine direction `δ`
and every level `m ∈ [j, K]`, with `a_m(W) δ (c)` the derivative at `W` of `W ↦ z_m(W)(c)`
(`differentiableAt_towerNewCoordC_apply_of_cone_of_local`) and
`μ_m = ∏_{m ≤ l < K} L^{-d} λ_l`: `∑_{c ∈ cone_m} ‖a_m(0) δ (c)‖ ≤ μ_m ∑_{l ∈ cone_K} ‖δ l‖` and
`∑_{c ∈ cone_m} ‖(a_m(Z) − a_m(0)) δ (c)‖ ≤ C₃ (Λ_m e) (μ_m ∑_{l ∈ cone_K} ‖δ l‖)`. -/
theorem sum_norm_fderiv_towerNewCoordC_apply_le_of_cone_of_local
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
      r / 4) {C₃ : ℝ}
    (hC₃ : C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2)
    (h3 : C₃ * ((∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) ≤ 1)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A}
    (hZ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖Z l‖ < e)
    (δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) :
    ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
        (towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)),
        ‖fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0 δ‖ ≤
      (∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))) *
        ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          (towerIndex L N K j l.site = c₀.site ∨
            towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
            towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)),
          ‖δ l‖ ∧
    ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
        (towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)),
        ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) Z -
          fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0) δ‖ ≤
      C₃ * ((∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) *
        ((∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))) *
          ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            (towerIndex L N K j l.site = c₀.site ∨
              towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)),
            ‖δ l‖) := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ,
      lam = fun l ↦ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := ⟨_, rfl⟩
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le N hN)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos hL0 _
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hρ₁0 : 0 < ρ₁ := he0.trans_le he
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) hK₂) hLd.le)
      (by positivity)
  have hlamL : ∀ l, j ≤ l → l < K → (L : ℝ) ≤ lam l := fun l hjl hlK ↦ by
    simp only [hlam]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg hC (hα (l + 1) (by omega) (by omega))))
  have hlam1 : ∀ l, j ≤ l → l < K → 1 ≤ lam l := fun l hjl hlK ↦ by
    linarith [hlamL l hjl hlK]
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, lam l) * e ≤ r / 4 := by
    simp only [hlam]
    exact h2
  have h3' : C₃ * ((∏ l ∈ Ico (j + 1) K, lam l) * e) ≤ 1 := by
    simp only [hlam]
    exact h3
  have hZ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖(0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l‖ < e := fun l _ _ ↦ by
    rw [Pi.zero_apply, norm_zero]
    exact he0
  have hz0 : ∀ i, j ≤ i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j l.site = c₀.site ∨
        towerIndex L N i j l.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N i j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N i j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      towerNewCoordC F U i 0 l = 0 := fun i hji hiK l hl ↦ by
    have h := (hS.norm_towerNewCoordC_apply_le_of_cone_of_local hC hL hN U c₀ h0 Y α hY hα hp hρ₁
      0 le_rfl
      (fun l _ _ ↦ ⟨by rw [Pi.zero_apply, norm_zero], by rw [Pi.zero_apply, norm_zero]; exact hρ₁0⟩)
      (by rw [mul_zero]; positivity) (by rw [mul_zero]; linarith) hji hiK l hl).2.2.2
    rw [mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hW : 0 ≤ ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)),
      ‖δ l‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨Wt, hWt⟩ : ∃ Wt : ℝ, Wt = ∑ l ∈ univ.filter
      (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ ((towerIndex L N K j l.site = c₀.site ∨
                towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) ∧
              (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
                towerIndex L N K j (l.site + Pi.single l.dir 1) =
                  c₀.site + Pi.single c₀.dir 1))),
      ‖δ l‖ := ⟨_, rfl⟩
  have hWt0 : 0 ≤ Wt := by rw [hWt]; exact hW
  rw [← hWt]
  have key : ∀ m, j ≤ m → m ≤ K →
      ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
          ((towerIndex L N m j c.site = c₀.site ∨
                towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
              (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
                towerIndex L N m j (c.site + Pi.single c.dir 1) =
                  c₀.site + Pi.single c₀.dir 1))),
          ‖fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0 δ‖ ≤
        (∏ l ∈ Ico m K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l) * Wt ∧
      ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
          ((towerIndex L N m j c.site = c₀.site ∨
                towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
              (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
                towerIndex L N m j (c.site + Pi.single c.dir 1) =
                  c₀.site + Pi.single c₀.dir 1))),
          ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) Z -
            fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0) δ‖ ≤
        C₃ * ((∏ l ∈ Ico m K, lam l) * e) *
          ((∏ l ∈ Ico m K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l) * Wt) := by
    intro m hjm hmK
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _
      have hc : ∀ c : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ((towerIndex L N K j c.site = c₀.site ∨
              towerIndex L N K j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N K j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N K j (c.site + Pi.single c.dir 1) =
                c₀.site + Pi.single c₀.dir 1)) →
          fderiv ℂ (fun W ↦ towerNewCoordC F U K W c) 0 =
              ContinuousLinearMap.proj (R := ℂ)
                (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ A) c ∧
            fderiv ℂ (fun W ↦ towerNewCoordC F U K W c) Z =
              ContinuousLinearMap.proj (R := ℂ)
                (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ A) c :=
        fun c hc ↦ ⟨fderiv_towerNewCoordC_self_apply F U hρ₁ c
          (by rw [Pi.zero_apply, norm_zero]; exact hρ₁0),
          fderiv_towerNewCoordC_self_apply F U hρ₁ c ((hZ c hc.1 hc.2).trans_le he)⟩
      simp only [Ico_self, prod_empty, one_mul]
      refine ⟨le_of_eq ?_, ?_⟩
      · rw [hWt]
        exact sum_congr rfl fun c hc' ↦ by rw [(hc c (mem_filter.1 hc').2).1]; rfl
      · rw [sum_eq_zero fun c hc' ↦ by
          rw [(hc c (mem_filter.1 hc').2).1, (hc c (mem_filter.1 hc').2).2, sub_self]
          simp]
        exact mul_nonneg (mul_nonneg hC₃0 he0.le) hWt0
    | of_succ m hmK ih =>
      intro hjm
      obtain ⟨ihl, ihg⟩ := ih (by omega)
      have hα' := hα (m + 1) (by omega) hmK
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
      have hs0 : 0 ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e :=
        mul_nonneg (mul_nonneg (by norm_num) hΛ0) he0.le
      have h5 := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j + 1) (b := m + 1) (by omega)
        (by omega)
      have hs : 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e ≤ r / 4 := by
        have h6 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0.le
        linarith
      have hiv : C₃ * ((∏ l ∈ Ico (m + 1) K, lam l) * e) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 he0.le) hC₃0).trans h3'
      obtain ⟨zh, hzh⟩ : ∃ zh : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A,
          zh = fun l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι ↦ if
              ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                  towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                  towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                    c₀.site + Pi.single c₀.dir 1))
            then towerNewCoordC F U (m + 1) Z l else 0 := ⟨_, rfl⟩
      obtain ⟨Dz, hDz⟩ : ∃ Dz : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (L * towerSize L N m)) ι → A),
          Dz = ContinuousLinearMap.pi fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
            if ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                  towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                  towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                    c₀.site + Pi.single c₀.dir 1))
            then fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) Z else 0 := ⟨_, rfl⟩
      obtain ⟨D0, hD0⟩ : ∃ D0 : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (L * towerSize L N m)) ι → A),
          D0 = ContinuousLinearMap.pi fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
            if ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                  towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                  towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                    c₀.site + Pi.single c₀.dir 1))
            then fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 else 0 := ⟨_, rfl⟩
      have hz0h : (fun l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι ↦ if
          ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))
          then towerNewCoordC F U (m + 1) 0 l else 0) = 0 := by
        funext l
        simp only [Pi.zero_apply]
        by_cases hl : ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
          exact hz0 (m + 1) (by omega) hmK l hl
        · exact ite_eq_right_of_eq_false _ _ (eq_false hl)
      have hzh1 : ‖zh‖ ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e := by
        refine (pi_norm_le_iff_of_nonneg hs0).2 fun l ↦ ?_
        simp only [hzh]
        by_cases hl : ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
          simp only [hlam]
          exact (hS.norm_towerNewCoordC_apply_le_of_cone_of_local hC hL hN U c₀ h0 Y α hY hα hp
            hρ₁ Z he0.le
            (fun l h1 h2 ↦ ⟨(hZ l h1 h2).le, (hZ l h1 h2).trans_le he⟩) h1 h2 (m := m + 1)
            (by omega) hmK l hl).2.2.2
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), norm_zero]
          exact hs0
      obtain ⟨Pz, hPz⟩ : ∃ Pz : (LatticeLink (ι → ZMod (L * towerSize L N m)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N m)) ι → A),
          Pz = ContinuousLinearMap.pi fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
            fderiv ℂ (fun z ↦ stepChartAt (stepNewAverageUnits F L) (towerSize L N m)
              (Y (m + 1)) z c) zh := ⟨_, rfl⟩
      obtain ⟨P0, hP0⟩ : ∃ P0 : (LatticeLink (ι → ZMod (L * towerSize L N m)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N m)) ι → A),
          P0 = ContinuousLinearMap.pi fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
            fderiv ℂ (fun z ↦ stepChartAt (stepNewAverageUnits F L) (towerSize L N m)
              (Y (m + 1)) z c) 0 := ⟨_, rfl⟩
      have hcut : ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
          ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) =
                c₀.site + Pi.single c₀.dir 1)) →
          (∀ w, ‖(Pz - P0) w c‖ ≤ 8 * B / r ^ 2 * (2 * (∏ l ∈ Ico (m + 1) K, lam l) * e) *
            ∑ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖w l‖) ∧
          (∀ w, ‖P0 w c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
              ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L (towerSize L N m) x = c.site),
                ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
            C₁' * α (m + 1) * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
              ∑ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖w l‖)) := by
        intro c hc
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
        have hcomp : (fun z ↦ stepChartAt (stepNewAverageUnits F L) (towerSize L N m)
            (Y (m + 1)) z c) = fun z ↦ stepChartAt (stepNewAverageUnits F L) (towerSize L N m)
              Y' z c :=
          funext fun z ↦ hS.stepChartAt_apply_congr hM fun l hl ↦ ⟨(hY'e l hl).symm, rfl⟩
        have hball : ∀ z : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → A, ‖z‖ < r →
            fderiv ℂ (fun z' ↦ stepChartAt (stepNewAverageUnits F L) (towerSize L N m)
              (Y (m + 1)) z' c) z = (ContinuousLinearMap.proj (R := ℂ)
                (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ A) c).comp
              (fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) Y') z) := by
          intro z hz
          rw [hcomp]
          exact (hasFDerivAt_pi'.1 ((hS.analyticOnNhd (towerSize L N m) hM Y' hY's hY'r z
            (mem_ball_zero_iff.2 hz)).differentiableAt.hasFDerivAt) c).fderiv
        have hPzc : ∀ w, Pz w c =
            fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) Y') zh w c :=
          fun w ↦ by
            rw [hPz, ContinuousLinearMap.pi_apply, hball zh (lt_of_le_of_lt hzh1 (by linarith))]
            rfl
        have hP0c : ∀ w, P0 w c =
            fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) Y') 0 w c :=
          fun w ↦ by
            rw [hP0, ContinuousLinearMap.pi_apply, hball 0 (by rw [norm_zero]; exact hr)]
            rfl
        refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
        · have e1 : (Pz - P0) w c = (fderiv ℂ (stepChartAt (stepNewAverageUnits F L)
              (towerSize L N m) Y') zh - fderiv ℂ (stepChartAt (stepNewAverageUnits F L)
                (towerSize L N m) Y') 0) w c := by
            simp only [_root_.sub_apply, Pi.sub_apply, hPzc, hP0c]
          rw [e1]
          exact hS.norm_fderiv_stepChartAt_sub_apply_le hM hY's hY'r hs0 hs hzh1 w c
        · rw [hP0c]
          exact hS.norm_fderiv_le (towerSize L N m) hM Y' hY's hY'r c (α (m + 1)) hα'
            (fun p hpc ↦ by
              rw [plaquetteHolonomy_expField_congr_of_corners c hY'e hpc]
              exact hp (m + 1) (by omega) hmK p fun x hx ↦
                towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc (hpc x hx)) w
      have hfZ : ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
          ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) =
                c₀.site + Pi.single c₀.dir 1)) →
          fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) Z δ = Pz (Dz δ) c := fun c hc ↦ by
        rw [(hS.differentiableAt_towerNewCoordC_apply_of_cone_of_local hC hL hN U c₀ h0 Y α hY hα
          hp hρ₁ he0 he h1 h2 hZ hjm hmK.le c hc).2 hmK, hPz, hzh, hDz]
        rfl
      have hf0 : ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
          ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) =
                c₀.site + Pi.single c₀.dir 1)) →
          fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0 δ = P0 (D0 δ) c := fun c hc ↦ by
        rw [(hS.differentiableAt_towerNewCoordC_apply_of_cone_of_local hC hL hN U c₀ h0 Y α hY hα
          hp hρ₁ he0 he h1 h2 hZ0 hjm hmK.le c hc).2 hmK, hz0h, hP0, hD0]
        rfl
      have hsD0 : ∑ l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι, ‖D0 δ l‖ =
          ∑ l ∈ univ.filter
          (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
          ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
          ‖fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 δ‖ := by
        rw [sum_filter]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [hD0, ContinuousLinearMap.pi_apply]
        by_cases hl : ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true hl)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hl),
            ite_eq_right_of_eq_false _ _ (eq_false hl)]
          simp
      have hsDd : ∑ l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι, ‖(Dz - D0) δ l‖ =
          ∑ l ∈ univ.filter
          (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
          ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
          ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) Z -
            fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0) δ‖ := by
        rw [sum_filter]
        refine sum_congr rfl fun l _ ↦ ?_
        have e1 : (Dz - D0) δ l = Dz δ l - D0 δ l := rfl
        rw [e1, hDz, hD0, ContinuousLinearMap.pi_apply, ContinuousLinearMap.pi_apply]
        by_cases hl : ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true hl),
            ite_eq_left_of_eq_true _ _ (eq_true hl), _root_.sub_apply]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hl),
            ite_eq_right_of_eq_false _ _ (eq_false hl),
            ite_eq_right_of_eq_false _ _ (eq_false hl)]
          simp
      have hcol := sum_filter_norm_comp_sub_comp_apply_le
        (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
            ((towerIndex L N m j c.site = c₀.site ∨
            towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
            towerIndex L N m j (c.site + Pi.single c.dir 1) =
              c₀.site + Pi.single c₀.dir 1)))
        (Pz := Pz) (P0 := P0) (Dz := Dz) (D0 := D0)
        (mul_nonneg hK₂ hs0) (mul_nonneg hC hα')
        (fun w c hc ↦ (hcut c hc).1 w) (fun w c hc ↦ (hcut c hc).2 w) δ
      have hlin := sum_filter_norm_le_of_lineSumKernelBound (mul_nonneg hC hα')
        (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
            ((towerIndex L N m j c.site = c₀.site ∨
            towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
            towerIndex L N m j (c.site + Pi.single c.dir 1) =
              c₀.site + Pi.single c₀.dir 1)))
        (w := D0 δ)
        (v := P0 (D0 δ)) (fun c hc ↦ (hcut c hc).2 (D0 δ))
      have hlm : (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (m + 1)) = lam m := by
        simp only [hlam]
      rw [hlm, hsD0] at hlin
      rw [hlm, hsD0, hsDd] at hcol
      have hlin' : ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
            ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
            ‖fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0 δ‖ ≤
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam m * ∑ l ∈ univ.filter
            (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
            ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
              (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                  c₀.site + Pi.single c₀.dir 1))),
            ‖fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 δ‖ :=
        (le_of_eq (sum_congr rfl fun c hc ↦ by rw [hf0 c (mem_filter.1 hc).2])).trans hlin
      have hcol' : ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
            ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
            ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) Z -
              fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0) δ‖ ≤
          2 * Fintype.card ι * (8 * B / r ^ 2 * (2 * (∏ l ∈ Ico (m + 1) K, lam l) * e)) *
            (∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
              ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                  towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                  towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                    c₀.site + Pi.single c₀.dir 1))),
              ‖fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 δ‖ +
            ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
              ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                  towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                  towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                    c₀.site + Pi.single c₀.dir 1))),
              ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) Z -
                fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0) δ‖) +
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam m *
            ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
              ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                  towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                  towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                    c₀.site + Pi.single c₀.dir 1))),
              ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) Z -
                fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0) δ‖ :=
        (le_of_eq (sum_congr rfl fun c hc ↦ by
          simp only [_root_.sub_apply, Pi.sub_apply, ContinuousLinearMap.comp_apply]
          rw [hfZ c (mem_filter.1 hc).2, hf0 c (mem_filter.1 hc).2])).trans hcol
      have ihl' : ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
            ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
            ‖fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 δ‖ ≤
          (∏ l ∈ Ico (m + 1) K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l) * Wt := ihl
      have ihg' : ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
            ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
            ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) Z -
              fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0) δ‖ ≤
          C₃ * ((∏ l ∈ Ico (m + 1) K, lam l) * e) *
            ((∏ l ∈ Ico (m + 1) K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l) * Wt) := ihg
      have hΛs : ∏ l ∈ Ico m K, lam l = lam m * ∏ l ∈ Ico (m + 1) K, lam l :=
        prod_eq_prod_Ico_succ_bot hmK lam
      have hμs : ∏ l ∈ Ico m K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l =
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam m *
            ∏ l ∈ Ico (m + 1) K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l :=
        prod_eq_prod_Ico_succ_bot hmK (fun l ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l)
      rw [hΛs, hμs]
      exact column_le_of_step hL2 (hlamL m hjm hmK) hLd hd0 hK₂ he0.le hΛ0 hμ0 hWt0 hC₃ hiv ihl'
        ihg' hlin' hcol'
  have hk := key m hjm hmK
  subst hlam
  exact hk

end IsStepChartAt

end LatticeGauge
